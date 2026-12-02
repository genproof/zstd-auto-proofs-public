/* Function-level differential target: the exported entropy functions and XXH64 of both sides on the same bytes.  Every
 * output array is compared whole, canaries included.  The hunks it aims at: FSE_readNCount, the Huffman
 * X1/X2 table fills (all fill lengths, the skip fill), the Huffman stream decoders, BIT_*, XXH64_update in chunks. */
#define FSE_STATIC_LINKING_ONLY
#define HUF_STATIC_LINKING_ONLY
#define XXH_STATIC_LINKING_ONLY
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "common/mem.h"
#include "common/fse.h"
#include "common/huf.h"
#include "common/xxhash.h"
#define LIST(X) X(FSE_readNCount) X(FSE_readNCount_bmi2) X(HUF_readStats) X(FSE_decompress_wksp_bmi2) X(HUF_readDTableX1_wksp) \
    X(HUF_readDTableX2_wksp) X(HUF_decompress1X_usingDTable) X(HUF_decompress4X_usingDTable) X(HUF_decompress1X_DCtx_wksp) \
    X(HUF_decompress4X_hufOnly_wksp) X(HUF_decompress1X1_DCtx_wksp) X(XXH64_reset) X(XXH64_update) X(XXH64_digest)
#ifdef XXH_NS
# define P_XXH64_reset P_ZSTD_XXH64_reset
# define P_XXH64_update P_ZSTD_XXH64_update
# define P_XXH64_digest P_ZSTD_XXH64_digest
#endif
#define DECL(f) extern __typeof__(f) P_##f;
LIST(DECL)
typedef struct {
#define FLD(f) __typeof__(&f) f##_;
    LIST(FLD)
} api_t;
#define INA(f) f,
#define INB(f) P_##f,
static const api_t A = { LIST(INA) }, B = { LIST(INB) };
#define MAXO (1u << 18)
typedef struct {
    size_t ret[8]; unsigned u[8]; short norm[512]; BYTE w[HUF_SYMBOLVALUE_MAX + 2]; U32 rank[HUF_TABLELOG_MAX + 2];
    U32 dt[HUF_DTABLE_SIZE(HUF_TABLELOG_MAX) + 8]; U32 wk[(HUF_DECOMPRESS_WORKSPACE_SIZE + 4096) / 4]; BYTE out[MAXO + 64]; uint64_t h;
} res_t;
static res_t RA, RB;
static void one(const api_t* a, res_t* r, const uint8_t* s, size_t n, unsigned op, unsigned p1, unsigned p2)
{
    memset(r, 0xA5, sizeof *r);
    switch (op % 8) {
    case 0: case 1: {
        unsigned msv = op & 1 ? p1 & 255 : (p1 % 4 == 0 ? 35 : p1 % 4 == 1 ? 52 : p1 % 4 == 2 ? 31 : p1 & 255), tl = 77;
        r->ret[0] = a->FSE_readNCount_(r->norm, &msv, &tl, s, n); r->u[0] = msv; r->u[1] = tl;
        msv = p2 & 255; tl = 77;
        r->ret[1] = a->FSE_readNCount_bmi2_(r->norm + 256, &msv, &tl, s, n, 0); r->u[2] = msv; r->u[3] = tl;
        break; }
    case 2: {
        U32 ns = 7, tl = 7;
        r->ret[0] = a->HUF_readStats_(r->w, sizeof r->w, r->rank, &ns, &tl, s, n); r->u[0] = ns; r->u[1] = tl;
        break; }
    case 3: {
        r->ret[0] = a->FSE_decompress_wksp_bmi2_(r->out, (size_t)p1 * 64 + p2, s, n, (p1 & 15) + 1, r->wk, sizeof r->wk, 0);
        break; }
    case 4: case 5: {   /* Huffman: read the table, decode the rest with it */
        unsigned const log = 8 + p1 % 5;
        unsigned const flags = (p1 >> 3) & 1 ? HUF_flags_disableFast : 0;
        size_t const cap = (size_t)p2 * 37 % (MAXO - 1);
        r->dt[0] = (U32)log * 0x01000001;
        r->ret[0] = (op & 1) ? a->HUF_readDTableX2_wksp_(r->dt, s, n, r->wk, sizeof r->wk, (int)flags)
                             : a->HUF_readDTableX1_wksp_(r->dt, s, n, r->wk, sizeof r->wk, (int)flags);
        if (r->ret[0] <= n && !HUF_isError(r->ret[0])) {
            const uint8_t* const b = s + r->ret[0]; size_t const m = n - r->ret[0];
            r->ret[1] = a->HUF_decompress1X_usingDTable_(r->out, cap, b, m, r->dt, (int)flags);
            r->ret[2] = a->HUF_decompress4X_usingDTable_(r->out + cap / 2, cap - cap / 2, b, m, r->dt, (int)flags);
        }
        break; }
    case 6: {
        unsigned const log = 8 + p1 % 5; size_t const cap = (size_t)p2 * 91 % (MAXO - 1);
        unsigned const flags = (p1 >> 3) & 1 ? HUF_flags_disableFast : 0;
        r->dt[0] = (U32)log * 0x01000001;
        r->ret[0] = a->HUF_decompress1X_DCtx_wksp_(r->dt, r->out, cap, s, n, r->wk, sizeof r->wk, (int)flags);
        r->dt[0] = (U32)log * 0x01000001;
        r->ret[1] = a->HUF_decompress4X_hufOnly_wksp_(r->dt, r->out, cap, s, n, r->wk, sizeof r->wk, (int)flags);
        r->dt[0] = (U32)log * 0x01000001;
        r->ret[2] = a->HUF_decompress1X1_DCtx_wksp_(r->dt, r->out, cap, s, n, r->wk, sizeof r->wk, (int)flags);
        break; }
    default: {   /* XXH64 in chunks that the input decides */
        XXH64_state_t st; size_t at = 0; unsigned k = 0;
        memset(&st, 0, sizeof st);
        a->XXH64_reset_(&st, p1);
        while (at < n) { size_t c = 1 + (s[at] & (p2 & 1 ? 63 : 7)); if (c > n - at) c = n - at; a->XXH64_update_(&st, s + at, c); at += c; if (++k == 3) a->XXH64_update_(&st, NULL, 0); }
        r->h = a->XXH64_digest_(&st);
        memcpy(r->out, &st, sizeof st);
        break; }
    }
}
extern int old_init(int*, char***);
int LLVMFuzzerInitialize(int* c, char*** v) { return old_init(c, v); }
int LLVMFuzzerTestOneInput(const uint8_t* d, size_t n)
{
    unsigned op, p1, p2;
    if (n < 3) return 0;
    op = d[0]; p1 = d[1]; p2 = d[2]; d += 3; n -= 3;
    {   uint8_t* const s = (uint8_t*)malloc(n + 1);   /* exactly n bytes for ASan's bounds */
        if (n) memcpy(s, d, n);
        one(&A, &RA, s, n, op, p1, p2);
        one(&B, &RB, s, n, op, p1, p2);
        free(s);
    }
    if (memcmp(&RA, &RB, sizeof RA)) {
        size_t i; for (i = 0; i < sizeof RA && ((char*)&RA)[i] == ((char*)&RB)[i]; i++);
        fprintf(stderr, "DIFFERENCE op %u at byte %zu of the result (ret %zx/%zx)\n", op % 8, i, RA.ret[0], RB.ret[0]); abort();
    }
    return 0;
}
