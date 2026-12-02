/* tables.c: the Huffman tables built from valid weights, all table logs, every fill length: a hash of the whole DTable, and the
 * tables' use on a random stream, so that two trees can be compared with diff.  Weights go in the direct (4-bit) form. */
#define HUF_STATIC_LINKING_ONLY
#define FSE_STATIC_LINKING_ONLY
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "common/mem.h"
#include "common/huf.h"
#define LOGMAX 12
static uint64_t H = 7, S = 88172645463325252ull;
static void mix(uint64_t v) { H = (H ^ v) * 0xff51afd7ed558ccdull; H ^= H >> 29; }
static uint64_t rnd(void) { S ^= S << 13; S ^= S >> 7; S ^= S << 17; return S; }
int main(void)
{
    static HUF_DTable dt[HUF_DTABLE_SIZE(LOGMAX) + 8]; static U32 wk[HUF_DECOMPRESS_WORKSPACE_SIZE_U32 * 2]; static BYTE src[256], weights[128], o[4096], in[4096];
    long it, ok = 0;
    for (it = 0; it < 400000; it++) {
        unsigned const n = 1 + (unsigned)(rnd() % 126), top = 1 + (unsigned)(rnd() % LOGMAX); unsigned i; uint64_t sum = 0, rest; unsigned log = 0; size_t r, k;
        for (i = 0; i < n; i++) { unsigned const w = (unsigned)(rnd() % 3 == 0 ? 0 : 1 + rnd() % top); weights[i] = (BYTE)w; if (w) sum += 1ull << (w - 1); }
        if (!sum) continue;
        while ((1ull << log) <= sum) log++;
        rest = (1ull << log) - sum;
        if (rest & (rest - 1) || log > LOGMAX) continue;
        src[0] = (BYTE)(127 + n); memset(src + 1, 0, 128);
        for (i = 0; i < n; i++) src[1 + i / 2] |= (BYTE)(i & 1 ? weights[i] : weights[i] << 4);
        for (k = 0; k < 2; k++) {
            memset(dt, 0xA5, sizeof dt); dt[0] = (HUF_DTable)((U32)LOGMAX * 0x01000001u);
            r = k ? HUF_readDTableX2_wksp(dt, src, 1 + (n + 1) / 2, wk, sizeof wk, 0) : HUF_readDTableX1_wksp(dt, src, 1 + (n + 1) / 2, wk, sizeof wk, 0);
            mix(r); { const BYTE* const p = (const BYTE*)dt; size_t j; for (j = 0; j < sizeof dt; j += 4) { U32 v; memcpy(&v, p + j, 4); mix(v); } }
            if (!HUF_isError(r)) { size_t const m = 64 + rnd() % 4000, q = 16 + rnd() % 1000; size_t j; ok++;
                for (j = 0; j < q; j++) in[j] = (BYTE)rnd(); in[q - 1] |= 1;
                mix(HUF_decompress1X_usingDTable(o, m, in, q, dt, 0)); { size_t z; for (z = 0; z < m; z++) mix(o[z]); } }
        }
        if ((it & 0xFFFF) == 0) { printf("tables %ld: %016llx\n", it, (unsigned long long)H); }
    }
    printf("tables ok %ld: %016llx\n", ok, (unsigned long long)H);
    return 0;
}
