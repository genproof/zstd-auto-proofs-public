/* edges.c: the boundaries of the rewritten tests, called directly, at every value near each boundary.  Built on one lib/ tree with
 * zstd_decompress_block.c included here, so that its static functions can be called; -DGP_SEQ_PTR where seq_t goes by pointer.
 * One line per group: a hash of every call's result and of the whole buffers, so that two trees can be compared with diff. */
#define ZSTD_STATIC_LINKING_ONLY
#include "decompress/zstd_decompress_block.c"
#include <stdio.h>
#include <stdlib.h>
#ifdef GP_SEQ_PTR
# define SEQ(s) (&(s))
#else
# define SEQ(s) (s)
#endif
static uint64_t H = 7;
static void mix(uint64_t v) { H = (H ^ v) * 0xff51afd7ed558ccdull; H ^= H >> 29; }
static void mixb(const BYTE* p, size_t n) { size_t i; for (i = 0; i < n; i++) mix(p[i]); }
static void report(const char* s) { printf("%s %016llx\n", s, (unsigned long long)H); H = 7; }
static BYTE out[1024], lit[1024], dict[1024];
static void fill(void) { size_t i; for (i = 0; i < sizeof out; i++) { out[i] = (BYTE)(i * 13 + 1); lit[i] = (BYTE)(i * 29 + 5); dict[i] = (BYTE)(i * 7 + 3); } }

static void bits(void)
{
    static BYTE buf[80]; size_t n, i; unsigned a, b, c;
    for (i = 0; i < sizeof buf; i++) buf[i] = (BYTE)(i * 37 + 11);
    for (n = 1; n <= 24; n++) for (a = 0; a <= 72; a++) for (b = 0; b <= 72; b += (b < 8 || b > 52) ? 1 : 5) for (c = 0; c <= 72; c += 8) {
        BIT_DStream_t d; size_t r; BYTE* const s = buf + 16; int k;
        s[n - 1] |= 1;
        r = BIT_initDStream(&d, s, n); mix(r); if (ERR_isError(r)) continue;
        for (k = 0; k < 3; k++) {
            BIT_DStream_status st;
            BIT_skipBits(&d, k == 0 ? a : k == 1 ? b : c);
            st = BIT_reloadDStream(&d);
            mix((uint64_t)st); mix(d.bitsConsumed); mix(d.bitContainer);
            mix(d.ptr >= (const char*)buf && d.ptr < (const char*)buf + sizeof buf ? (uint64_t)(d.ptr - (const char*)buf) : 999);
            mix(BIT_endOfDStream(&d));
        }
    }
    report("BIT_reloadDStream");
}
static void copies(void)
{
    ptrdiff_t d; size_t len; int room;
    for (d = -48; d <= 48; d++) for (len = 0; len <= 72; len++) for (room = 0; room <= 72; room++) {
        BYTE* const op = out + 256; const BYTE* const ip = op + d;
        fill(); ZSTD_safecopy(op, op + room, ip, (ptrdiff_t)len, d <= -8 || d >= 8 ? ZSTD_no_overlap : ZSTD_overlap_src_before_dst); mixb(out, 512);
    }
    report("ZSTD_safecopy");
    for (d = -48; d <= 48; d++) for (len = 0; len <= 72; len++) {
        BYTE* const op = out + 256; const BYTE* const ip = op + d;
        fill(); ZSTD_safecopyDstBeforeSrc(op, ip, len); mixb(out, 512);
    }
    report("ZSTD_safecopyDstBeforeSrc");
}
static const size_t LL[] = { 0, 1, 7, 8, 15, 16, 17, 31, 32, 33, 40 };
static const size_t ML[] = { 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 40, 64 };
static const size_t OF[] = { 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 24, 40 };
static void seqs(int which)
{
    size_t a, b, c; int room, w, e;
    for (room = 0; room <= 104; room++) for (a = 0; a < sizeof LL / sizeof *LL; a++) for (b = 0; b < sizeof ML / sizeof *ML; b++)
    for (c = 0; c < sizeof OF / sizeof *OF + 5; c++) for (w = 0; w <= 40; w += 8) for (e = 0; e < 2; e++) {
        BYTE* const prefix = out + 192; BYTE* const op = prefix + 64; BYTE* const oend = op + room;
        const BYTE* const oend_w = oend - w; const BYTE* litp = lit + 64; const BYTE* const litLimit = lit + 64 + (e ? LL[a] : LL[a] + 24);
        const BYTE* const dictEnd = dict + 256; const BYTE* const vstart = dictEnd - (prefix - out) * 0 - 200 + 0;
        seq_t s; size_t r; size_t const base = (size_t)(op + LL[a] - prefix);
        s.litLength = LL[a]; s.matchLength = ML[b];
        s.offset = c < sizeof OF / sizeof *OF ? OF[c] : base + ML[b] + (c - sizeof OF / sizeof *OF) - 2;   /* a match that ends at dictEnd, and next to it */
        fill();
        {   const BYTE* const virt = prefix - (dictEnd - (dict + 56));
            switch (which) {
            case 0: r = ZSTD_execSequence(op, oend, SEQ(s), &litp, litLimit, prefix, virt, dictEnd); break;
            case 1: r = ZSTD_execSequenceEnd(op, oend, SEQ(s), &litp, litLimit, prefix, virt, dictEnd); break;
            case 2: r = ZSTD_execSequenceSplitLitBuffer(op, oend, oend_w, SEQ(s), &litp, litLimit, prefix, virt, dictEnd); break;
            default: r = ZSTD_execSequenceEndSplitLitBuffer(op, oend, oend_w, SEQ(s), &litp, litLimit, prefix, virt, dictEnd); break;
            }
        }
        (void)vstart; mix(r); mix((uint64_t)(litp - lit)); mixb(out + 192, 320);
    }
    report(which == 0 ? "ZSTD_execSequence" : which == 1 ? "ZSTD_execSequenceEnd" : which == 2 ? "ZSTD_execSequenceSplitLitBuffer" : "ZSTD_execSequenceEndSplitLitBuffer");
}
static void headers(void)
{
    ZSTD_DCtx* const x = ZSTD_createDCtx(); static BYTE s[32]; size_t n; unsigned v, w; int nb;
    ZSTD_decompressBegin(x);
    for (n = 0; n <= 8; n++) for (v = 0; v < 256; v++) for (w = 0; w < 256; w += (n > 2 ? 17 : 1)) {
        size_t r; s[0] = (BYTE)v; s[1] = (BYTE)w; s[2] = 0xA5; s[3] = 0x00; s[4] = 0x3C; nb = -1;
        { BYTE* const q = malloc(n ? n : 1); memcpy(q, s, n); r = ZSTD_decodeSeqHeaders(x, &nb, q, n); free(q); }
        mix(r); mix((uint64_t)nb);
    }
    ZSTD_freeDCtx(x); report("ZSTD_decodeSeqHeaders");
}
static void dictionaries(const char* file)
{
    static BYTE d[1 << 20]; FILE* const f = fopen(file, "rb"); size_t n, cut;
    if (!f) return;
    n = fread(d, 1, sizeof d, f); fclose(f);
    for (cut = 0; cut <= n && cut <= 2048; cut++) {
        BYTE* const q = malloc(cut ? cut : 1); ZSTD_DDict* dd; ZSTD_DCtx* const x = ZSTD_createDCtx(); size_t r;
        memcpy(q, d, cut); dd = ZSTD_createDDict(q, cut); mix(dd != NULL); if (dd) mix(ZSTD_getDictID_fromDDict(dd));
        r = ZSTD_DCtx_loadDictionary_advanced(x, q, cut, ZSTD_dlm_byCopy, ZSTD_dct_fullDict); mix(r);
        ZSTD_freeDDict(dd); ZSTD_freeDCtx(x); free(q);
    }
    report("dictionary cut at every length");
}
int main(int ac, char** av)
{
    int i;
    bits(); copies(); for (i = 0; i < 4; i++) seqs(i); headers();
    if (ac > 1) dictionaries(av[1]);
    return 0;
}
