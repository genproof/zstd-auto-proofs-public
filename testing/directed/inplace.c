/* inplace.c: decoding with src inside dst or dst inside src, at every offset between them.  One line per frame and capacity:
 * a hash of (offset, return value, whole buffer after the call) over all offsets, one-shot and streamed, so that two builds can
 * be compared with diff.  Frames: built here (raw and RLE blocks, in sizes that make the limit of in-place decoding matter), and
 * any files named on the command line. */
#define ZSTD_STATIC_LINKING_ONLY
#include "zstd.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { unsigned char b[4096]; size_t n, c; } frame_t;
static void hdr(frame_t* f) { static const unsigned char h[6] = { 0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x00 }; memcpy(f->b, h, 6); f->n = 6; f->c = 0; }
static void bh(frame_t* f, unsigned size, unsigned type, unsigned last) { unsigned v = (size << 3) | (type << 1) | last; f->b[f->n++] = v & 255; f->b[f->n++] = (v >> 8) & 255; f->b[f->n++] = (v >> 16) & 255; }
static void raw(frame_t* f, unsigned s, unsigned last) { unsigned i; bh(f, s, 0, last); for (i = 0; i < s; i++) f->b[f->n++] = (unsigned char)(i * 7 + 3); f->c += s; }
static void rle(frame_t* f, unsigned s, unsigned last) { bh(f, s, 1, last); f->b[f->n++] = 0xC3; f->c += s; }
static uint64_t mix(uint64_t h, uint64_t v) { h = (h ^ v) * 0xff51afd7ed558ccdull; return h ^ (h >> 29); }
static uint64_t hbuf(const unsigned char* p, size_t n) { uint64_t h = 1; size_t i; for (i = 0; i < n; i++) h = mix(h, p[i]); return h; }
static void one(const char* name, const unsigned char* f, size_t n, size_t c)
{
    static const int extra[] = { -1, 0, 1, 2, 16, 40, 64 };
    size_t k; int mode;
    for (k = 0; k < sizeof extra / sizeof *extra; k++) for (mode = 0; mode < 2; mode++) {
        size_t const cap = (size_t)((long)c + extra[k] < 0 ? 0 : (long)c + extra[k]);
        size_t const m = n + cap + 64, span = 3 * m; long d; uint64_t h = 7; unsigned errs = 0, oks = 0;
        unsigned char* const b = malloc(span);
        ZSTD_DCtx* const x = ZSTD_createDCtx();
        long const step = (long)(n + cap) > 6000 ? (long)(n + cap) / 3000 : 1;
        for (d = -(long)(n + 8); d <= (long)(cap + 8); d += step) {   /* src = dst + d */
            unsigned char* const dst = b + m; unsigned char* const src = dst + d; size_t r, ip = 0, op = 0;
            memset(b, 0x5A, span); memmove(src, f, n);
            ZSTD_DCtx_reset(x, ZSTD_reset_session_and_parameters);
            if (mode == 0) r = ZSTD_decompressDCtx(x, dst, cap, src, n);
            else { ZSTD_inBuffer i; ZSTD_outBuffer o; i.src = src; i.size = n; i.pos = 0; o.dst = dst; o.size = cap; o.pos = 0;
                   r = ZSTD_decompressStream(x, &o, &i); ip = i.pos; op = o.pos; }
            if (ZSTD_isError(r)) errs++; else oks++;
            h = mix(mix(mix(mix(mix(h, (uint64_t)d), ZSTD_isError(r) ? (uint64_t)ZSTD_getErrorCode(r) + (1ull << 40) : r), ip), op), hbuf(b, span));
        }
        printf("%s cap %zu %s: ok %u, errors %u, %016llx\n", name, cap, mode ? "stream" : "one-shot", oks, errs, (unsigned long long)h);
        ZSTD_freeDCtx(x); free(b);
    }
}
int main(int ac, char** av)
{
    frame_t f; int i; unsigned s, t;
    for (s = 0; s <= 40; s += 8) { char nm[64]; hdr(&f); rle(&f, 16 + s, 1); snprintf(nm, sizeof nm, "rle%u", 16 + s); one(nm, f.b, f.n, f.c); }
    for (s = 0; s <= 24; s += 4) for (t = 8; t <= 48; t += 20) { char nm[64]; hdr(&f); raw(&f, s, 0); rle(&f, t, 1); snprintf(nm, sizeof nm, "raw%u+rle%u", s, t); one(nm, f.b, f.n, f.c); }
    for (s = 1; s <= 25; s += 8) { char nm[64]; hdr(&f); rle(&f, s, 0); raw(&f, 12, 0); rle(&f, 30, 1); snprintf(nm, sizeof nm, "rle%u+raw12+rle30", s); one(nm, f.b, f.n, f.c); }
    for (i = 1; i + 1 < ac; i += 2) {
        FILE* const q = fopen(av[i + 1], "rb"); static unsigned char buf[1 << 20]; size_t const n = fread(buf, 1, sizeof buf, q); fclose(q);
        one(av[i], buf, n, (size_t)ZSTD_getFrameContentSize(buf, n));
    }
    return 0;
}
