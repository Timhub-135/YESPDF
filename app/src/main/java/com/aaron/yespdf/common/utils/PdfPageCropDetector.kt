package com.aaron.yespdf.common.utils

import android.content.Context
import android.graphics.Bitmap
import android.graphics.Color
import android.graphics.RectF
import android.os.ParcelFileDescriptor
import android.util.Log
import com.shockwave.pdfium.PdfDocument
import com.shockwave.pdfium.PdfiumCore
import java.io.ByteArrayInputStream
import java.io.ByteArrayOutputStream
import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.File
import java.io.FileInputStream
import java.io.FileOutputStream
import java.security.MessageDigest
import java.util.Arrays
import java.util.LinkedHashMap
import java.util.zip.CRC32

/**
 * Detects the horizontal content area of every page of a PDF file.
 *
 * Each page is rendered once at low resolution. The dominant, uniform page
 * background is treated as blank margin; pixels that differ from it are ink.
 * The leftmost and rightmost columns containing enough ink define the content
 * area, which is padded by a small safety margin. Only the left and right
 * sides are ever cropped, and the result is normalized to the full page:
 * `RectF(left, 0f, right, 1f)`.
 *
 * The detector is deliberately conservative. A page keeps the full page
 * (0, 0, 1, 1) when it is blank, when the background is textured (photographs,
 * noisy scans), when content / rules / borders reach the page edges or span
 * the whole width, when the would-be margins still contain ink, or when the
 * page cannot be rendered. A complete failure to open or read the document
 * returns null so the caller can fall back to normal rendering.
 *
 * Results are cached in memory and in a small persistent disk cache under
 * `context.cacheDir/page_crops`. Both caches are keyed by absolute path + file
 * size + modification time + password fingerprint (SHA-256); the disk cache
 * identity additionally includes a cache/algorithm version. Only successful
 * detections are stored. The caches are best effort: a cache miss or an I/O
 * error never changes the detection result.
 *
 * [detect] is blocking only on a cache miss; it is thread-safe and should be
 * called off the main thread. [getCached] is a cache-only peek that never opens
 * or renders pages and is safe to call from the main thread.
 */
object PdfPageCropDetector {

    private const val TAG = "PdfPageCropDetector"

    // --- low resolution render used for detection -------------------------
    private const val RENDER_TARGET_WIDTH = 360
    private const val RENDER_MAX_HEIGHT = 800
    private const val MIN_RENDER_WIDTH = 48
    private const val MIN_RENDER_HEIGHT = 24

    // --- crop geometry, all fractions of the page width --------------------
    /** Safety padding added to both sides of the detected content. */
    private const val PADDING_FRACTION = 0.02f
    /** A crop is never narrower than half of the page. */
    private const val MIN_CROP_WIDTH = 0.5f
    /** Content wider than this is full-width content; keep the whole page. */
    private const val FULL_WIDTH_CONTENT_FRACTION = 0.94f
    /** Crops that would barely remove anything are not worth applying. */
    private const val NO_CROP_WIDTH = 0.98f

    // --- image analysis thresholds -----------------------------------------
    /** Channel difference from the background above which a pixel is ink. */
    private const val INK_CHANNEL_DELTA = 40
    /** Fraction of a column's height that must be ink for it to be content. */
    private const val COLUMN_INK_FRACTION = 0.006f
    /**
     * Ink allowed in a would-be side margin. A horizontal rule or page border
     * that crosses the margin contributes a full row/column of ink and pushes
     * this far above the limit, while scattered scan noise stays below it.
     */
    private const val MARGIN_INK_FRACTION = 0.001f
    /** The background must cover at least this share of the page. */
    private const val MIN_BACKGROUND_FRACTION = 0.30f
    /** Luminance window used to look for the dominant background colour. */
    private const val BACKGROUND_PEAK_RADIUS = 4
    /** Luminance window treated as "the same colour as the background". */
    private const val BACKGROUND_SAMPLE_RADIUS = 8
    /** Above this fraction of ink the page is image-like; keep the full page. */
    private const val MAX_INK_COVERAGE = 0.35f
    /**
     * Maximum mean luminance difference between neighbouring background pixels.
     * Paper / clean scans are close to 0; photographs and heavily textured
     * backgrounds are much higher and are left uncropped.
     */
    private const val MAX_BACKGROUND_ROUGHNESS = 2.0f
    /**
     * Outermost rows ignored when measuring ink. Rasterisers can leave a thin
     * one-pixel page-edge artefact that must not be mistaken for a margin rule.
     */
    private const val EDGE_IGNORE_ROWS = 2
    /**
     * If ink reaches within this many columns of a page edge, the margin on
     * that side is not blank (e.g. a full-page border), so keep the full page.
     */
    private const val EDGE_TOUCH_COLUMNS = 1

    // --- in-memory cache ----------------------------------------------------
    private const val CACHE_MAX_ENTRIES = 8
    private val cacheLock = Any()
    private val detectLock = Any()
    /** Access-order map: the first entry is the least recently used one. */
    private val cache = LinkedHashMap<CacheKey, Array<RectF>>(16, 0.75f, true)
    private val HEX_DIGITS = "0123456789abcdef".toCharArray()

    // --- persistent disk cache ----------------------------------------------
    // Directory: context.cacheDir/page_crops
    // File name: <sha256(identity)>.crops
    // File layout (big-endian):
    //   "YESPCROP" (8 bytes) | int version | int pageCount |
    //   pageCount * (float left, float top, float right, float bottom) |
    //   int CRC32 over all preceding bytes.
    // Identity = cache version + absolute path + size + mtime +
    //            SHA-256(password) (or a hash-code fallback).
    /**
     * Bump this when the on-disk layout or the detection algorithm changes.
     * It is part of the cache-file identity and is also written into every
     * file, so files from an older version are never read as current data.
     */
    private const val CACHE_VERSION = 1
    private const val CACHE_DIR_NAME = "page_crops"
    private const val CACHE_FILE_SUFFIX = ".crops"
    private const val TEMP_FILE_SUFFIX = ".tmp"
    private const val CACHE_MAGIC_SIZE = 8
    private val CACHE_MAGIC = "YESPCROP".toByteArray(Charsets.US_ASCII)
    /** magic (8) + format version (4) + page count (4). */
    private const val CACHE_HEADER_BYTES = CACHE_MAGIC_SIZE + 4 + 4
    /** left, top, right, bottom as IEEE-754 floats per page. */
    private const val CACHE_RECORD_BYTES = 16
    private const val CACHE_CRC_BYTES = 4
    /**
     * Upper bound for persisted page counts (and therefore for the cache-file
     * size). This keeps [getCached] a genuinely small read on the main thread;
     * larger results are still kept in the in-memory cache of this process.
     */
    private const val MAX_CACHED_PAGES = 8192
    private const val MAX_CACHE_FILE_BYTES =
            CACHE_HEADER_BYTES + MAX_CACHED_PAGES * CACHE_RECORD_BYTES + CACHE_CRC_BYTES
    /** Float slack used when validating cached rectangles against the contract. */
    private const val CACHE_RECT_EPSILON = 0.002f
    /** Best-effort total size / entry budget for the disk cache. */
    private const val DISK_CACHE_MAX_BYTES = 2L * 1024L * 1024L
    private const val DISK_CACHE_MAX_FILES = 64
    /** Age after which an orphaned temp file from a crashed write is removed. */
    private const val TEMP_FILE_MAX_AGE_MS = 60L * 60L * 1000L

    /**
     * Cache identity. The password is represented only by its SHA-256
     * fingerprint (or a hash-code fallback if SHA-256 were unavailable).
     */
    private data class CacheKey(
            val path: String,
            val fileSize: Long,
            val lastModified: Long,
            val passwordFingerprint: String
    )

    /**
     * Detects normalized side crops for every page of the PDF at [path].
     *
     * @return one `RectF(left, 0f, right, 1f)` per page (page order), relative
     *         to the full page; or `null` when the document could not be opened
     *         or read at all (the caller should then render without crops).
     *         Individual blank / noisy / failed pages are represented by the
     *         full-page rectangle `RectF(0f, 0f, 1f, 1f)`.
     *
     * This method never throws. It blocks while rendering only on a cache miss;
     * cached results (memory or disk) are returned immediately. Call it off the
     * main thread. It is safe for concurrent callers; successful results are
     * cached in memory and persisted. Use [getCached] for a cache-only peek.
     */
    fun detect(context: Context, path: String, password: String?): Array<RectF>? {
        try {
            if (path.isEmpty()) return null
            val file = File(path)
            if (!file.exists() || !file.isFile) return null
            if (Thread.currentThread().isInterrupted) return null

            val key = CacheKey(
                    file.absolutePath,
                    file.length(),
                    file.lastModified(),
                    passwordFingerprint(password)
            )

            // Cache-only checks first: memory, then the persistent disk cache.
            // A hit on either one never opens or renders the PDF.
            val memoryHit = getMemoryCached(key)
            if (memoryHit != null) return memoryHit
            val diskHit = readDiskCache(context, key)
            if (diskHit != null) {
                putMemoryCached(key, diskHit)
                return copyRects(diskHit)
            }

            // Serialize actual detection: concurrent callers for the same file
            // then share the cached result instead of rendering it twice.
            synchronized(detectLock) {
                val memoryAgain = getMemoryCached(key)
                if (memoryAgain != null) return memoryAgain
                val diskAgain = readDiskCache(context, key)
                if (diskAgain != null) {
                    putMemoryCached(key, diskAgain)
                    return copyRects(diskAgain)
                }

                val result = detectDocument(context, file, password)
                if (result == null) return null

                putMemoryCached(key, result)
                // Persistence is best effort and must never fail the caller.
                writeDiskCache(context, key, result)
                return copyRects(result)
            }
        } catch (t: Throwable) {
            Log.w(TAG, "Page margin detection failed", t)
            return null
        }
    }

    /**
     * Cache-only lookup for a result previously produced by [detect].
     *
     * Checks the in-memory cache first and then the persistent disk cache. It
     * never opens the PDF with PDFium, never renders or scans pages, creates no
     * directories and writes no files. The only I/O is stat-ing the source PDF
     * and reading one bounded cache file, so it is safe to call on the main
     * thread for an instant-hit load. A disk hit is also promoted into the
     * in-memory cache.
     *
     * @return a private copy of the cached per-page crops, or null on a miss,
     *         when the source file is absent, or on any error. It never triggers
     *         detection; a miss simply means the caller has to call [detect].
     */
    fun getCached(context: Context, path: String, password: String?): Array<RectF>? {
        try {
            if (path.isEmpty()) return null
            val file = File(path)
            if (!file.exists() || !file.isFile) return null

            val key = CacheKey(
                    file.absolutePath,
                    file.length(),
                    file.lastModified(),
                    passwordFingerprint(password)
            )
            val memoryHit = getMemoryCached(key)
            if (memoryHit != null) return memoryHit

            val diskHit = readDiskCache(context, key) ?: return null
            putMemoryCached(key, diskHit)
            return copyRects(diskHit)
        } catch (t: Throwable) {
            return null
        }
    }

    /**
     * Opens the document, renders each page and returns the per-page crops.
     * Returns null only when the document itself cannot be used; a page that
     * fails individually simply keeps the full page.
     */
    private fun detectDocument(context: Context, file: File, password: String?): Array<RectF>? {
        val appContext = context.applicationContext ?: context
        val core = PdfiumCore(appContext)
        var descriptor: ParcelFileDescriptor? = null
        var document: PdfDocument? = null
        try {
            val fd = ParcelFileDescriptor.open(file, ParcelFileDescriptor.MODE_READ_ONLY)
            descriptor = fd
            val doc = core.newDocument(fd, password)
            document = doc

            val pageCount = core.getPageCount(doc)
            if (pageCount <= 0) return null

            val crops = Array(pageCount) { fullPage() }
            var analyzedPages = 0
            var index = 0
            while (index < pageCount) {
                if (Thread.currentThread().isInterrupted) return null
                val rect = try {
                    detectPage(core, doc, index)
                } catch (t: Throwable) {
                    Log.w(TAG, "Unable to analyse page " + (index + 1) + "; using the full page", t)
                    null
                }
                if (rect != null) {
                    crops[index] = rect
                    analyzedPages++
                }
                index++
            }
            if (analyzedPages == 0) return null
            return crops
        } catch (t: Throwable) {
            Log.w(TAG, "Unable to read PDF for margin detection", t)
            return null
        } finally {
            val doc = document
            if (doc != null) {
                try {
                    core.closeDocument(doc)
                } catch (t: Throwable) {
                    Log.w(TAG, "Unable to close PDF after margin detection", t)
                }
            }
            val fd = descriptor
            if (fd != null) {
                try {
                    fd.close()
                } catch (ignored: Throwable) {
                    // Already closed by closeDocument, or never fully opened.
                }
            }
        }
    }

    /**
     * Renders one page and analyses it. Returns null when this page could not
     * be rendered (the caller then keeps the full page).
     */
    private fun detectPage(core: PdfiumCore, document: PdfDocument, pageIndex: Int): RectF? {
        // Page size in pixels at the device density. Only its aspect ratio is
        // used: the low resolution render size is chosen below.
        val pageSize = core.getPageSize(document, pageIndex)
        val pageWidth = pageSize.width
        val pageHeight = pageSize.height
        if (pageWidth <= 0 || pageHeight <= 0) return null

        val aspect = pageHeight.toFloat() / pageWidth.toFloat()
        if (aspect.isNaN() || aspect.isInfinite() || aspect <= 0f) return null

        var renderWidth = RENDER_TARGET_WIDTH
        var renderHeight = Math.round(renderWidth * aspect)
        if (renderHeight > RENDER_MAX_HEIGHT) {
            renderHeight = RENDER_MAX_HEIGHT
            renderWidth = Math.round(renderHeight / aspect)
        }
        if (renderWidth < MIN_RENDER_WIDTH || renderHeight < MIN_RENDER_HEIGHT) {
            // Very long strip or very wide banner: the low resolution render
            // would not be reliable, so keep the full page.
            return fullPage()
        }

        if (core.openPage(document, pageIndex) == 0L) return null

        var bitmap: Bitmap? = null
        try {
            val width = renderWidth
            val height = renderHeight
            val rendered = Bitmap.createBitmap(width, height, Bitmap.Config.ARGB_8888)
            bitmap = rendered
            rendered.eraseColor(Color.WHITE)
            // The native bitmap renderer takes the destination size explicitly,
            // so the page is rendered directly at (width x height). Annotations
            // are skipped, matching the viewer's default (annotationRendering false).
            core.renderPageBitmap(document, rendered, pageIndex, 0, 0, width, height, false)

            val pixels = IntArray(width * height)
            rendered.getPixels(pixels, 0, width, 0, 0, width, height)
            return analyzePage(pixels, width, height)
        } finally {
            val rendered = bitmap
            if (rendered != null) {
                try {
                    rendered.recycle()
                } catch (ignored: Throwable) {
                    // Nothing useful can be done if recycling fails.
                }
            }
        }
    }

    /**
     * Pixel analysis for one rendered page. Always returns a valid crop; the
     * full page is returned whenever the page is not a clean paper-like page
     * that can be cropped safely.
     */
    private fun analyzePage(pixels: IntArray, width: Int, height: Int): RectF {
        val total = width * height
        if (total <= 0) return fullPage()

        // 1. Luminance of every pixel + histogram.
        val luminance = ByteArray(total)
        val histogram = IntArray(256)
        var index = 0
        while (index < total) {
            val color = pixels[index]
            val r = (color shr 16) and 0xFF
            val g = (color shr 8) and 0xFF
            val b = color and 0xFF
            val lum = (r * 77 + g * 150 + b * 29) shr 8
            luminance[index] = lum.toByte()
            histogram[lum]++
            index++
        }

        // 2. Dominant background luminance (smoothed histogram peak). This
        //    adapts to off-white / coloured paper and to light text on a dark
        //    page, unlike a hard-coded "white" threshold.
        var backgroundLum = 0
        var bestCount = -1
        var candidate = 0
        while (candidate < 256) {
            var count = 0
            val from = Math.max(0, candidate - BACKGROUND_PEAK_RADIUS)
            val to = Math.min(255, candidate + BACKGROUND_PEAK_RADIUS)
            var bin = from
            while (bin <= to) {
                count += histogram[bin]
                bin++
            }
            if (count > bestCount) {
                bestCount = count
                backgroundLum = candidate
            }
            candidate++
        }

        // 3. Average RGB of the pixels close to that peak, plus how much of the
        //    page the background covers.
        var sumR = 0
        var sumG = 0
        var sumB = 0
        var backgroundCount = 0
        index = 0
        while (index < total) {
            val lum = luminance[index].toInt() and 0xFF
            if (Math.abs(lum - backgroundLum) <= BACKGROUND_SAMPLE_RADIUS) {
                val color = pixels[index]
                sumR += (color shr 16) and 0xFF
                sumG += (color shr 8) and 0xFF
                sumB += color and 0xFF
                backgroundCount++
            }
            index++
        }
        if (backgroundCount == 0) return fullPage()
        if (backgroundCount.toFloat() / total.toFloat() < MIN_BACKGROUND_FRACTION) {
            // No dominant uniform background: photograph, artwork or heavy scan.
            return fullPage()
        }
        val backgroundR = sumR / backgroundCount
        val backgroundG = sumG / backgroundCount
        val backgroundB = sumB / backgroundCount

        // 4. Background texture guard. Photos and dirty scans have rough
        //    backgrounds; paper and clean scans are almost flat.
        val roughness = backgroundRoughness(luminance, width, height, backgroundLum)
        if (roughness > MAX_BACKGROUND_ROUGHNESS) return fullPage()

        // 5. Ink mask. The outermost rows are ignored so a one-pixel rasteriser
        //    edge artefact does not look like a margin rule.
        val inkRowsFrom = EDGE_IGNORE_ROWS
        val inkRowsTo = height - EDGE_IGNORE_ROWS
        val effectiveHeight = inkRowsTo - inkRowsFrom
        if (effectiveHeight <= 0) return fullPage()
        val columnInk = IntArray(width)
        var inkPixels = 0
        var y = inkRowsFrom
        while (y < inkRowsTo) {
            val rowStart = y * width
            var x = 0
            while (x < width) {
                val color = pixels[rowStart + x]
                val r = (color shr 16) and 0xFF
                val g = (color shr 8) and 0xFF
                val b = color and 0xFF
                if (Math.abs(r - backgroundR) > INK_CHANNEL_DELTA ||
                        Math.abs(g - backgroundG) > INK_CHANNEL_DELTA ||
                        Math.abs(b - backgroundB) > INK_CHANNEL_DELTA) {
                    columnInk[x]++
                    inkPixels++
                }
                x++
            }
            y++
        }
        if (inkPixels.toFloat() / total.toFloat() > MAX_INK_COVERAGE) {
            // Image-heavy page: keep the full page rather than risk cutting it.
            return fullPage()
        }

        // 6. Content columns: a column needs a minimum amount of ink, which
        //    ignores isolated specks and one-pixel rules while keeping text.
        val minColumnInk = Math.max(2,
                Math.ceil(effectiveHeight * COLUMN_INK_FRACTION.toDouble()).toInt())
        var leftPx = -1
        var rightPx = -1
        var x = 0
        while (x < width) {
            if (columnInk[x] >= minColumnInk) {
                if (leftPx < 0) leftPx = x
                rightPx = x
            }
            x++
        }
        if (leftPx < 0) return fullPage() // blank page
        if (leftPx <= EDGE_TOUCH_COLUMNS || rightPx >= width - 1 - EDGE_TOUCH_COLUMNS) {
            // Ink reaches a page edge (full-page border, bleed, edge-to-edge
            // content); the margin there is not blank, so a one-sided crop
            // would clip it. Keep the full page.
            return fullPage()
        }
        val contentWidthPx = rightPx - leftPx + 1
        if (contentWidthPx.toFloat() / width.toFloat() >= FULL_WIDTH_CONTENT_FRACTION) {
            // Full-width content: nothing meaningful to trim.
            return fullPage()
        }

        // 7. A rule / border / noise inside the would-be margins means those
        //    margins are not blank. A hairline gives ~1/height ink density per
        //    margin (well above the limit); paper grain and speckles stay below.
        var leftInk = 0
        x = 0
        while (x < leftPx) {
            leftInk += columnInk[x]
            x++
        }
        var rightInk = 0
        x = rightPx + 1
        while (x < width) {
            rightInk += columnInk[x]
            x++
        }
        val leftArea = leftPx * effectiveHeight
        val rightArea = (width - rightPx - 1) * effectiveHeight
        if (leftArea > 0 && leftInk.toFloat() / leftArea.toFloat() > MARGIN_INK_FRACTION) {
            return fullPage()
        }
        if (rightArea > 0 && rightInk.toFloat() / rightArea.toFloat() > MARGIN_INK_FRACTION) {
            return fullPage()
        }

        // 8. Normalize, add safety padding and enforce the half-page minimum.
        var left = Math.max(0f, leftPx.toFloat() / width.toFloat() - PADDING_FRACTION)
        var right = Math.min(1f, (rightPx + 1).toFloat() / width.toFloat() + PADDING_FRACTION)
        if (right - left < MIN_CROP_WIDTH) {
            val missing = MIN_CROP_WIDTH - (right - left)
            left -= missing / 2f
            right += missing / 2f
            if (left < 0f) {
                right = Math.min(1f, right - left)
                left = 0f
            }
            if (right > 1f) {
                left = Math.max(0f, left - (right - 1f))
                right = 1f
            }
        }
        if (right - left >= NO_CROP_WIDTH) return fullPage()
        return RectF(left, 0f, right, 1f)
    }

    /**
     * Mean absolute luminance difference between horizontally/vertically
     * adjacent pixels that both belong to the background class. Close to 0 for
     * flat paper, several units for photographs / textured scans.
     */
    private fun backgroundRoughness(luminance: ByteArray, width: Int, height: Int,
                                    backgroundLum: Int): Float {
        var sum = 0L
        var pairs = 0L
        var y = 0
        while (y < height) {
            val rowStart = y * width
            var previous = luminance[rowStart].toInt() and 0xFF
            var previousIsBackground = Math.abs(previous - backgroundLum) <= BACKGROUND_SAMPLE_RADIUS
            var x = 1
            while (x < width) {
                val current = luminance[rowStart + x].toInt() and 0xFF
                val currentIsBackground = Math.abs(current - backgroundLum) <= BACKGROUND_SAMPLE_RADIUS
                if (previousIsBackground && currentIsBackground) {
                    sum += Math.abs(current - previous)
                    pairs++
                }
                previous = current
                previousIsBackground = currentIsBackground
                x++
            }
            y++
        }
        var x = 0
        while (x < width) {
            var previous = luminance[x].toInt() and 0xFF
            var previousIsBackground = Math.abs(previous - backgroundLum) <= BACKGROUND_SAMPLE_RADIUS
            var row = 1
            while (row < height) {
                val current = luminance[row * width + x].toInt() and 0xFF
                val currentIsBackground = Math.abs(current - backgroundLum) <= BACKGROUND_SAMPLE_RADIUS
                if (previousIsBackground && currentIsBackground) {
                    sum += Math.abs(current - previous)
                    pairs++
                }
                previous = current
                previousIsBackground = currentIsBackground
                row++
            }
            x++
        }
        if (pairs == 0L) return 0f
        return sum.toFloat() / pairs.toFloat()
    }

    // --- memory cache -------------------------------------------------------

    private fun getMemoryCached(key: CacheKey): Array<RectF>? {
        synchronized(cacheLock) {
            val hit = cache[key]
            if (hit != null) return copyRects(hit)
        }
        return null
    }

    private fun putMemoryCached(key: CacheKey, crops: Array<RectF>) {
        synchronized(cacheLock) {
            cache[key] = copyRects(crops)
            while (cache.size > CACHE_MAX_ENTRIES) {
                val iterator = cache.keys.iterator()
                if (!iterator.hasNext()) break
                iterator.next()
                iterator.remove() // least recently used (access-order map)
            }
        }
    }

    // --- disk cache ---------------------------------------------------------

    /**
     * Cache directory, optionally creating it. [getCached] passes create=false
     * so a lookup never writes to the file system.
     */
    private fun cacheDirectory(context: Context, create: Boolean): File? {
        return try {
            val appContext = context.applicationContext ?: context
            val base: File = appContext.cacheDir ?: return null
            val directory = File(base, CACHE_DIR_NAME)
            if (create && !directory.exists()) directory.mkdirs()
            if (!directory.isDirectory) return null
            directory
        } catch (t: Throwable) {
            null
        }
    }

    /**
     * Cache file name: SHA-256 over cache version + identity fields. Neither the
     * path nor the password appears in the name in clear text.
     */
    private fun diskCacheFileName(key: CacheKey): String? {
        val identity = StringBuilder()
                .append(CACHE_VERSION)
                .append('\u0000')
                .append(key.path)
                .append('\u0000')
                .append(key.fileSize)
                .append('\u0000')
                .append(key.lastModified)
                .append('\u0000')
                .append(key.passwordFingerprint)
                .toString()
        val hash = sha256HexOrNull(identity) ?: return null
        return hash + CACHE_FILE_SUFFIX
    }

    /** Reads and strictly validates a disk-cache entry; null on any miss/error. */
    private fun readDiskCache(context: Context, key: CacheKey): Array<RectF>? {
        return try {
            val directory = cacheDirectory(context, create = false) ?: return null
            val fileName = diskCacheFileName(key) ?: return null
            val file = File(directory, fileName)
            if (!file.isFile) return null
            val data = readBoundedBytes(file, MAX_CACHE_FILE_BYTES) ?: return null
            decodeCache(data)
        } catch (t: Throwable) {
            null
        }
    }

    /**
     * Persists a successful result. Best effort only: failures are ignored and
     * never affect detect(). Results larger than [MAX_CACHED_PAGES] stay in the
     * memory cache only.
     */
    private fun writeDiskCache(context: Context, key: CacheKey, crops: Array<RectF>) {
        try {
            if (crops.isEmpty() || crops.size > MAX_CACHED_PAGES) return
            val bytes = encodeCache(crops) ?: return
            val directory = cacheDirectory(context, create = true) ?: return
            val fileName = diskCacheFileName(key) ?: return
            val target = File(directory, fileName)
            val temp = File(directory, fileName + TEMP_FILE_SUFFIX)

            var opened: FileOutputStream? = null
            var written = false
            try {
                val stream = FileOutputStream(temp)
                opened = stream
                stream.write(bytes)
                stream.flush()
                written = true
            } catch (t: Throwable) {
                // Fall through and clean up the temp file below.
            } finally {
                val stream = opened
                if (stream != null) {
                    try {
                        stream.close()
                    } catch (t: Throwable) {
                        // Ignore close failures on a best-effort cache write.
                    }
                }
            }
            if (!written) {
                temp.delete()
                return
            }

            // Rename is atomic on Android when source and target share the same
            // directory, so readers only ever see a complete old or new file.
            var renamed = temp.renameTo(target)
            if (!renamed && target.exists() && target.delete()) {
                // Some file systems refuse to replace an existing target:
                // retry after removing the stale entry.
                renamed = temp.renameTo(target)
            }
            if (!renamed) {
                temp.delete()
                return
            }
            pruneDiskCache(directory)
        } catch (t: Throwable) {
            // The cache is an optimization; never let it affect the caller.
        }
    }

    /**
     * Keeps the disk cache within [DISK_CACHE_MAX_BYTES] / [DISK_CACHE_MAX_FILES]
     * by deleting the least recently written files, and removes old temp files.
     * Only called from the background detection path.
     */
    private fun pruneDiskCache(directory: File) {
        try {
            val files = directory.listFiles() ?: return
            val now = System.currentTimeMillis()
            var totalBytes = 0L
            val cacheFiles = ArrayList<File>()
            for (file in files) {
                if (!file.isFile) continue
                val name = file.name
                if (name.endsWith(CACHE_FILE_SUFFIX)) {
                    cacheFiles.add(file)
                    totalBytes += file.length()
                } else if (name.endsWith(TEMP_FILE_SUFFIX)) {
                    if (now - file.lastModified() > TEMP_FILE_MAX_AGE_MS) file.delete()
                }
            }
            if (cacheFiles.size <= DISK_CACHE_MAX_FILES && totalBytes <= DISK_CACHE_MAX_BYTES) return

            val oldestFirst = cacheFiles.sortedBy { it.lastModified() }
            var remaining = cacheFiles.size
            for (file in oldestFirst) {
                if (remaining <= DISK_CACHE_MAX_FILES && totalBytes <= DISK_CACHE_MAX_BYTES) break
                val size = file.length()
                if (file.delete()) {
                    totalBytes -= size
                    remaining--
                }
            }
        } catch (t: Throwable) {
            // Best effort only.
        }
    }

    /**
     * Serializes the per-page crops into the versioned binary format described
     * at the cache constants. Returns null when there is nothing valid to write.
     */
    private fun encodeCache(crops: Array<RectF>): ByteArray? {
        if (crops.isEmpty() || crops.size > MAX_CACHED_PAGES) return null
        return try {
            for (index in crops.indices) {
                val rect = crops[index]
                if (!isValidCachedRect(rect.left, rect.top, rect.right, rect.bottom)) return null
            }
            val payloadBuffer = ByteArrayOutputStream(CACHE_HEADER_BYTES + crops.size * CACHE_RECORD_BYTES)
            val output = DataOutputStream(payloadBuffer)
            output.write(CACHE_MAGIC)
            output.writeInt(CACHE_VERSION)
            output.writeInt(crops.size)
            for (index in crops.indices) {
                val rect = crops[index]
                output.writeFloat(rect.left)
                output.writeFloat(rect.top)
                output.writeFloat(rect.right)
                output.writeFloat(rect.bottom)
            }
            output.flush()
            val payload = payloadBuffer.toByteArray()
            val crc = CRC32()
            crc.update(payload)
            val value = crc.value.toInt()
            val result = ByteArray(payload.size + CACHE_CRC_BYTES)
            System.arraycopy(payload, 0, result, 0, payload.size)
            result[payload.size] = (value ushr 24).toByte()
            result[payload.size + 1] = (value ushr 16).toByte()
            result[payload.size + 2] = (value ushr 8).toByte()
            result[payload.size + 3] = value.toByte()
            result
        } catch (t: Throwable) {
            null
        }
    }

    /**
     * Strict parser: verifies the CRC, magic, format version, exact file size and
     * every rectangle before returning anything. Any mismatch returns null.
     */
    private fun decodeCache(data: ByteArray): Array<RectF>? {
        if (data.size < CACHE_HEADER_BYTES + CACHE_CRC_BYTES) return null
        return try {
            val storedCrc = readIntBigEndian(data, data.size - CACHE_CRC_BYTES)
            val crc = CRC32()
            crc.update(data, 0, data.size - CACHE_CRC_BYTES)
            if (storedCrc != crc.value.toInt()) return null

            val input = DataInputStream(ByteArrayInputStream(data))
            val magic = ByteArray(CACHE_MAGIC_SIZE)
            input.readFully(magic)
            if (!Arrays.equals(magic, CACHE_MAGIC)) return null
            if (input.readInt() != CACHE_VERSION) return null
            val pageCount = input.readInt()
            if (pageCount <= 0 || pageCount > MAX_CACHED_PAGES) return null
            val expectedSize = CACHE_HEADER_BYTES + pageCount * CACHE_RECORD_BYTES + CACHE_CRC_BYTES
            if (data.size != expectedSize) return null

            val rects = ArrayList<RectF>(pageCount)
            var index = 0
            while (index < pageCount) {
                val left = input.readFloat()
                val top = input.readFloat()
                val right = input.readFloat()
                val bottom = input.readFloat()
                if (!isValidCachedRect(left, top, right, bottom)) return null
                rects.add(RectF(left, top, right, bottom))
                index++
            }
            // Consume (and re-check) the CRC trailer; total size was validated,
            // so there can be no trailing bytes.
            if (input.readInt() != storedCrc) return null
            rects.toTypedArray()
        } catch (t: Throwable) {
            null
        }
    }

    private fun readIntBigEndian(data: ByteArray, offset: Int): Int {
        return ((data[offset].toInt() and 0xFF) shl 24) or
                ((data[offset + 1].toInt() and 0xFF) shl 16) or
                ((data[offset + 2].toInt() and 0xFF) shl 8) or
                (data[offset + 3].toInt() and 0xFF)
    }

    /**
     * Enforces the detector's output contract on cached values: finite floats,
     * full page height, left/right crop within [0,1] and at least half a page.
     */
    private fun isValidCachedRect(left: Float, top: Float, right: Float, bottom: Float): Boolean {
        if (left.isNaN() || left.isInfinite() || top.isNaN() || top.isInfinite() ||
                right.isNaN() || right.isInfinite() || bottom.isNaN() || bottom.isInfinite()) {
            return false
        }
        // This format version only stores horizontal (left/right) crops.
        if (top != 0f || bottom != 1f) return false
        if (left < 0f || left > 0.5f + CACHE_RECT_EPSILON) return false
        if (right < 0.5f - CACHE_RECT_EPSILON || right > 1f) return false
        val width = right - left
        return width >= MIN_CROP_WIDTH - CACHE_RECT_EPSILON && width <= 1f + CACHE_RECT_EPSILON
    }

    /**
     * Reads a whole file only if its length is in (0, maxBytes]. Also rejects a
     * file whose length grew between stat and read. Returns null on any problem.
     */
    private fun readBoundedBytes(file: File, maxBytes: Int): ByteArray? {
        var opened: FileInputStream? = null
        return try {
            val length = file.length()
            if (length <= 0L || length > maxBytes.toLong()) return null
            val buffer = ByteArray(length.toInt())
            val input = FileInputStream(file)
            opened = input
            var offset = 0
            while (offset < buffer.size) {
                val count = input.read(buffer, offset, buffer.size - offset)
                if (count < 0) return null
                offset += count
            }
            // Reject a file that grew after its length was sampled.
            if (input.read() != -1) return null
            buffer
        } catch (t: Throwable) {
            null
        } finally {
            val stream = opened
            if (stream != null) {
                try {
                    stream.close()
                } catch (t: Throwable) {
                    // Ignore close failures on a read-only cache file.
                }
            }
        }
    }

    /**
     * Passwords are only retained as a SHA-256 fingerprint in the cache keys and
     * cache-file identity; plaintext passwords are never stored.
     * (A null / empty password means "no password".)
     */
    private fun passwordFingerprint(password: String?): String {
        if (password.isNullOrEmpty()) return ""
        // SHA-256 always exists on Android; keep a stable fallback anyway.
        return sha256HexOrNull(password) ?: password.hashCode().toString()
    }

    private fun sha256HexOrNull(text: String): String? {
        return try {
            val digest = MessageDigest.getInstance("SHA-256")
                    .digest(text.toByteArray(Charsets.UTF_8))
            val builder = StringBuilder(digest.size * 2)
            for (b in digest) {
                val value = b.toInt() and 0xFF
                builder.append(HEX_DIGITS[value ushr 4])
                builder.append(HEX_DIGITS[value and 0x0F])
            }
            builder.toString()
        } catch (t: Throwable) {
            null
        }
    }

    /** Always hand out private copies so callers / the cache cannot alias. */
    private fun copyRects(source: Array<RectF>): Array<RectF> {
        return Array(source.size) { index ->
            val rect = source[index]
            RectF(rect.left, rect.top, rect.right, rect.bottom)
        }
    }

    private fun fullPage(): RectF = RectF(0f, 0f, 1f, 1f)
}
