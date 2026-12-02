/* The driver of one decoder: interprets a script of API calls on one set of objects, never resetting between
 * operations unless the script says so.  Compiled per tree; DRV_VERIFIED: the verified configuration's API. */
#define ZSTD_STATIC_LINKING_ONLY
#define ZSTD_DISABLE_DEPRECATE_WARNINGS
#include <string.h>
#include "zstd.h"
#include "common/zstd_internal.h"
#include "common/zstd_trace.h"
#include "decompress/zstd_decompress_internal.h"
#include "drvapi.h"
#define T(x) tr(__LINE__, (uint64_t)(x))
#define TH(p, n) trh(__LINE__, (p), (n))

#ifdef DRV_VERIFIED
extern ZSTD_DCtx* ZSTD_createDCtx_advancedP(const ZSTD_customMem*);
extern ZSTD_DDict* ZSTD_createDDict_advancedP(const void*, size_t, ZSTD_dictLoadMethod_e, ZSTD_dictContentType_e, const ZSTD_customMem*);
#endif
static ZSTD_customMem const CM = { gp_custom_alloc, gp_custom_free, (void*)0x1234 };
static ZSTD_customMem const CM0 = { NULL, NULL, NULL };
static ZSTD_customMem const CMBAD = { gp_custom_alloc, NULL, NULL };

static ZSTD_DCtx* mk_dctx(const ZSTD_customMem* m, int stream)
{
#if defined(DRV_VERIFIED) && defined(DRV_PATCHED)
    (void)stream; return ZSTD_createDCtx_advancedP(m);
#else
    return stream ? ZSTD_createDStream_advanced(*m) : ZSTD_createDCtx_advanced(*m);
#endif
}
static ZSTD_DDict* mk_ddict(const void* d, size_t n, ZSTD_dictLoadMethod_e l, ZSTD_dictContentType_e c, const ZSTD_customMem* m)
{
#if defined(DRV_VERIFIED) && defined(DRV_PATCHED)
    return ZSTD_createDDict_advancedP(d, n, l, c, m);
#else
    return ZSTD_createDDict_advanced(d, n, l, c, *m);
#endif
}

/* the trace hooks: a caller of the library may define them */
#if ZSTD_TRACE
ZSTD_TraceCtx ZSTD_trace_decompress_begin(struct ZSTD_DCtx_s const* d) { T(nptr(d)); return 7; }
void ZSTD_trace_decompress_end(ZSTD_TraceCtx c, ZSTD_Trace const* t)
{
    T(c); T(t->version); T(t->streaming); T(t->dictionaryID); T(t->dictionarySize); T(t->uncompressedSize); T(t->compressedSize);
    T(nptr(t->dctx));
}
ZSTD_TraceCtx ZSTD_trace_compress_begin(struct ZSTD_CCtx_s const* c) { (void)c; return 0; }
void ZSTD_trace_compress_end(ZSTD_TraceCtx c, ZSTD_Trace const* t) { (void)c; (void)t; }
#endif

/* ---- the whole state of a context, field by field ---- */
struct DD { void* dictBuffer; const void* dictContent; size_t dictSize; ZSTD_entropyDTables_t entropy; U32 dictID;
            U32 entropyPresent; ZSTD_customMem cMem; };

static void dump_ddict(const ZSTD_DDict* dd)
{
    const struct DD* const d = (const struct DD*)(const void*)dd;
    if (!d) { T(0); return; }
    T(nptr(d)); T(nptr(d->dictBuffer)); T(nptr(d->dictContent)); T(d->dictSize);
    TH(&d->entropy, sizeof d->entropy); T(d->dictID); T(d->entropyPresent);
    T(nptr((void*)d->cMem.customAlloc)); T(nptr((void*)d->cMem.customFree)); T((uint64_t)(uintptr_t)d->cMem.opaque);
}

/* the contexts; nctx gives a pointer into one, or into a freed block, in the form every traced pointer takes (nptr) */
static ZSTD_DCtx* C[2];
static uint64_t nctx(const ZSTD_DCtx* c, const void* p)
{
    uint64_t const v = nptr(p);
    (void)c;
    return v;
}

static void dump_dctx(const ZSTD_DCtx* c)
{
    if (!c) { T(0); return; }
    T(nptr(c->LLTptr)); T(nptr(c->MLTptr)); T(nptr(c->OFTptr)); T(nptr(c->HUFptr));
#ifndef DRV_NO_INTERNAL_BYTES
    TH(&c->entropy, sizeof c->entropy);
    TH(c->workspace, sizeof c->workspace);
#endif
    T(nptr(c->previousDstEnd)); T(nptr(c->prefixStart)); T(nptr(c->virtualStart)); T(nptr(c->dictEnd));
    T(c->expected);
    T(c->fParams.frameContentSize); T(c->fParams.windowSize); T(c->fParams.blockSizeMax); T(c->fParams.frameType);
    T(c->fParams.headerSize); T(c->fParams.dictID); T(c->fParams.checksumFlag);
    T(c->processedCSize); T(c->decodedSize); T(c->bType); T(c->stage); T(c->litEntropy); T(c->fseEntropy);
    TH(&c->xxhState, sizeof c->xxhState);
    T(c->headerSize); T(c->format); T(c->forceIgnoreChecksum); T(c->validateChecksum); T(nctx(c, c->litPtr));
    T(nptr((void*)c->customMem.customAlloc)); T(nptr((void*)c->customMem.customFree)); T((uint64_t)(uintptr_t)c->customMem.opaque);
    T(c->litSize); T(c->rleSize); T(c->staticSize ? (c->staticSize) : 0); T(c->isFrameDecompression);
    T(nptr(c->ddictLocal)); T(nptr(c->ddict)); T(c->dictID);
#ifndef DRV_NO_COLD
    T(c->ddictIsCold);
#endif
    T(c->dictUses);
    T(nptr(c->ddictSet)); T(c->refMultipleDDicts); T(c->disableHufAsm); T(c->maxBlockSizeParam);
    T(c->streamStage); T(nptr(c->inBuff)); T(c->inBuffSize); T(c->inPos); T(c->maxWindowSize); T(nptr(c->outBuff));
    T(c->outBuffSize); T(c->outStart); T(c->outEnd); T(c->lhSize);
    T(c->hostageByte); T(c->noForwardProgress); T(c->outBufferMode);
    T(nptr(c->expectedOutBuffer.dst)); T(c->expectedOutBuffer.size); T(c->expectedOutBuffer.pos);
    T(nctx(c, c->litBuffer)); T(nctx(c, c->litBufferEnd)); T(c->litBufferLocation);
#ifndef DRV_NO_INTERNAL_BYTES
    TH(c->litExtraBuffer, sizeof c->litExtraBuffer);
    TH(c->headerBuffer, sizeof c->headerBuffer);
    if (c->inBuff && c->inBuffSize + c->outBuffSize) TH(c->inBuff, c->inBuffSize + c->outBuffSize);
#endif
    T(c->oversizedDuration);
    if (c->ddictSet) { T(c->ddictSet->ddictPtrTableSize); T(c->ddictSet->ddictPtrCount); }
}

/* ---- the script ---- */
static const job_t* J;
static const uint8_t* sp; static const uint8_t* se;
static unsigned rd8(void) { return sp < se ? *sp++ : 0; }
static unsigned rd16(void) { unsigned a = rd8(); return a | rd8() << 8; }
static unsigned rd32(void) { unsigned a = rd16(); return a | rd16() << 16; }
#define NCTX 2
#define NDD 4
static int cStatic[NCTX]; static int began[NCTX];
static ZSTD_DDict* D[NDD]; static int dStatic[NDD];
static unsigned char* srcU[NBLOB];         /* the caller's copies of the blobs */
static unsigned char* dictU[NDICT];
static ZSTD_inBuffer SI; static ZSTD_outBuffer SO; static int sBlob; static size_t siN;   /* siN: SI.src's length */
static size_t blPos, blOut; static unsigned char* blDst; static size_t blCap;

#define BIGOUT (768u << 10)
static size_t pick_cap(unsigned sel, size_t content)
{
    unsigned const d = rd8();
    size_t n;
    switch (sel & 7) {
    case 0: case 1: n = content; break;
    case 2: n = content > d ? content - d : 0; break;
    case 3: n = content + d; break;
    case 4: n = 0; break;
    case 5: n = d; break;
    case 6: n = content + (128u << 10) + 64 + d * 4; break;     /* room for the literals after the block */
    default: n = content + (size_t)d * 1024; break;
    }
    return n > BIGOUT ? BIGOUT : n;
}

static const unsigned char* src_of(unsigned b, size_t* n, size_t* content)
{
    b %= NBLOB;
    if (!srcU[b]) { srcU[b] = (unsigned char*)u_buf_nofill(J->blobs[b].n); if (J->blobs[b].n) memcpy(srcU[b], J->blobs[b].p, J->blobs[b].n); }
    *n = J->blobs[b].n; *content = J->blobs[b].content;
    return srcU[b];
}
static const unsigned char* dict_of(unsigned b, size_t* n)
{
    b %= NDICT;
    if (!dictU[b]) { dictU[b] = (unsigned char*)u_buf_nofill(J->dicts[b].n); if (J->dicts[b].n) memcpy(dictU[b], J->dicts[b].p, J->dicts[b].n); }
    *n = J->dicts[b].n;
    return dictU[b];
}

/* a context keeps pointers into the DDict it decoded with (HUFptr, ...): a caller's use of them after the free would be its own error */
#define NKEEP 64
static ZSTD_DDict* keep[NKEEP]; static unsigned nKeep;
static void keepdd(ZSTD_DDict* d) { if (nKeep < NKEEP) keep[nKeep++] = d; }

/* A static context's workspace: the caller's bytes, zero or not.  A zero one has a NULL customMem, so upstream falls back on
 * malloc and goes on, and that path is compared.  A non-zero one would call those bytes: the guard in fuzz.c. */
static void ws_fill(void* w, size_t n, unsigned kind)
{
    memset(w, (kind & 8) ? 0 : 0x5A, n);
    if (!(kind & 8) && drv_static_guard() && n >= sizeof(ZSTD_DCtx)) {
        ((ZSTD_DCtx*)w)->customMem.customAlloc = gp_ws_alloc;
        ((ZSTD_DCtx*)w)->customMem.customFree = gp_ws_free;
    }
}

static void make_ctx(int i, unsigned kind)
{
    cStatic[i] = 0; began[i] = 0;
    switch (kind % 8) {
    default: C[i] = ZSTD_createDCtx(); break;
    case 1: C[i] = ZSTD_createDStream(); break;
    case 2: C[i] = mk_dctx(&CM, 0); break;
    case 3: C[i] = mk_dctx(&CM, 1); break;
    case 4: C[i] = mk_dctx(&CM0, 0); break;
    case 5: {   size_t const n = ZSTD_estimateDCtxSize();
                void* const w = u_ws(n);
                T((n)); ws_fill(w, n, kind);
                C[i] = ZSTD_initStaticDCtx(w, n); cStatic[i] = 1; break; }
    case 6: {   size_t const n = ZSTD_estimateDStreamSize((size_t)1 << (10 + rd8() % 12));
                void* const w = u_ws(n);
                T((n)); ws_fill(w, n, kind);
                C[i] = ZSTD_initStaticDStream(w, n); cStatic[i] = 1; break; }
    case 7: C[i] = mk_dctx(&CMBAD, 0); break;
    }
    T(nptr(C[i]));
    if (!C[i]) C[i] = mk_dctx(&CM, 0);
}
static void free_ctx(int i)
{
    if (!C[i]) return;
    if (cStatic[i]) { T(ZSTD_freeDCtx(C[i])); C[i] = NULL; }
    else { T(ZSTD_freeDCtx(C[i])); C[i] = NULL; }
    cStatic[i] = 0;
}
static void free_dd(int i) { if (D[i]) { T(ZSTD_freeDDict(D[i])); D[i] = NULL; } }

static void info(const unsigned char* s, size_t n)
{
    ZSTD_FrameHeader h; size_t r;
    T(ZSTD_getFrameContentSize(s, n)); T(ZSTD_getDecompressedSize(s, n)); T(ZSTD_findFrameCompressedSize(s, n));
    T(ZSTD_findDecompressedSize(s, n)); T(ZSTD_decompressBound(s, n)); T(ZSTD_decompressionMargin(s, n));
    {   unsigned const v = ZSTD_getDictID_fromFrame(s, n); T(v); }
    T(ZSTD_frameHeaderSize(s, n)); T(ZSTD_isFrame(s, n)); T(ZSTD_isSkippableFrame(s, n));
    memset(&h, 0x5a, sizeof h);
    r = ZSTD_getFrameHeader(&h, s, n); T(r); TH(&h, sizeof h);
    memset(&h, 0x5a, sizeof h);
    r = ZSTD_getFrameHeader_advanced(&h, s, n, ZSTD_f_zstd1_magicless); T(r); TH(&h, sizeof h);
    {   unsigned char out[64]; unsigned variant = 99;
        memset(out, 0x77, sizeof out);
        r = ZSTD_readSkippableFrame(out, sizeof out, &variant, s, n); T(r); T(variant); TH(out, sizeof out);
        r = ZSTD_readSkippableFrame(NULL, 0, NULL, s, n); T(r);
    }
}
static void sizes(ZSTD_DCtx* c)
{
    T((ZSTD_sizeof_DCtx(c))); T((ZSTD_sizeof_DStream(c))); T((ZSTD_estimateDCtxSize())); T(ZSTD_nextSrcSizeToDecompress(c));
#if DEBUGLEVEL >= 1
    /* A context no decoding has begun on has never written stage: ZSTD_nextInputType's assert(0) fires on such a byte when it is
     * out of the enum's range.  The same test on both sides; the input is saved. */
    if ((unsigned)c->stage > (unsigned)ZSTDds_skipFrame) { T(0xA55E7); drv_note_stop(); } else
#endif
    T(ZSTD_nextInputType(c));
    T(ZSTD_DStreamInSize()); T(ZSTD_DStreamOutSize());
    T((ZSTD_estimateDStreamSize(1u << 17))); T(ZSTD_estimateDDictSize(1000, ZSTD_dlm_byCopy)); T(ZSTD_estimateDDictSize(1000, ZSTD_dlm_byRef));
    {   int i, v;
        for (i = 0; i < 1010; i += (i == 9 ? 991 : 1)) {
            size_t r; v = 0x5a5a; r = ZSTD_DCtx_getParameter(c, (ZSTD_dParameter)i, &v); T(r); T(v);
#ifndef DRV_VERIFIED
            {   ZSTD_bounds const b = ZSTD_dParam_getBounds((ZSTD_dParameter)i); T(b.error); T(b.lowerBound); T(b.upperBound); }
#endif
        } }
}

static void op_stream(ZSTD_DCtx* c)
{
    unsigned const steps = 1 + rd8() % 24;
    unsigned s;
    if (!SI.src) { size_t n, content; SI.src = src_of((unsigned)sBlob, &n, &content); siN = n; }
    if (!SO.dst) SO.dst = u_buf(BIGOUT);
    for (s = 0; s < steps; s++) {
        unsigned const f = rd8();
        size_t r;
        size_t want = (f & 3) == 0 ? rd8() % 4 : (f & 3) == 1 ? rd8() : (f & 3) == 2 ? (size_t)rd16() : 0x7fffffff;
        size_t room = (f & 12) == 0 ? rd8() % 4 : (f & 12) == 4 ? rd8() : (f & 12) == 8 ? (size_t)rd16() * 4 : 0x7fffffff;
        size_t const srcEnd = siN;
        ZSTD_inBuffer in = SI; ZSTD_outBuffer out = SO;
        in.size = in.pos + want > srcEnd || want == 0x7fffffff ? srcEnd : in.pos + want;
        if (f & 128) { /* an unchanged output size: what ZSTD_d_stableOutBuffer asks for */ }
        else { size_t const lim = SO.size; (void)lim; out.size = out.pos + room > BIGOUT || room == 0x7fffffff ? BIGOUT : out.pos + room; }
        if (f & 16) { /* a NULL buffer when empty: F9 */
            if (in.size == 0 && in.pos == 0) in.src = NULL;
            if (out.size == 0 && out.pos == 0) out.dst = NULL;
        }
        r = ZSTD_decompressStream(c, &out, &in);
       
        T(r); T(in.pos); T(in.size); T(out.pos); T(out.size); T(nptr(in.src)); T(nptr(out.dst));
        SI.pos = in.pos; SI.size = in.size; if (in.src) SI.src = in.src;
        SO.pos = out.pos; SO.size = out.size; if (out.dst) SO.dst = out.dst;
        if ((f & 96) == 96) break;
    }
}

static void adjacent(ZSTD_DCtx* c, unsigned a)
{
    size_t dn, n, content; unsigned k;
    const unsigned char* const dict = dict_of(a >> 3, &dn);
    const unsigned char* const s = src_of(a >> 5, &n, &content);
    size_t const cap = pick_cap(rd8(), content);
    unsigned char* dst; size_t r;
    switch (a & 7) {
    default: {   /* dst right after zstd's copy of a dictionary: a DDict */
        ZSTD_DDict* const dd = mk_ddict(dict, dn, ZSTD_dlm_byCopy, ZSTD_dct_auto, &CM);
        T(dd != NULL);
        if (!dd) return;
        dst = hp_top(cap);
        for (k = 0; k < 1 + (a >> 7); k++) { r = ZSTD_decompress_usingDDict(c, dst, cap, s, n, dd); T(r); }
        TH(dst, cap);
        keepdd(dd);
        break; }
    case 1: {   /* the same, through the context's own DDict */
        r = ZSTD_DCtx_loadDictionary(c, dict, dn); T(r);
        dst = hp_top(cap);
        r = ZSTD_decompressDCtx(c, dst, cap, s, n); T(r);
        TH(dst, cap);
        break; }
    case 2: {   /* dst right after the caller's dictionary (by reference): a contiguous prefix */
        unsigned char* const b = (unsigned char*)u_buf(dn + cap);
        if (dn) memcpy(b, dict, dn);
        r = ZSTD_decompress_usingDict(c, b + dn, cap, s, n, b, dn); T(r);
        break; }
    case 3: {   /* a by-reference DDict */
        unsigned char* const b = (unsigned char*)u_buf(dn + cap);
        ZSTD_DDict* dd;
        if (dn) memcpy(b, dict, dn);
        dd = ZSTD_createDDict_byReference(b, dn);
        T(dd != NULL);
        if (!dd) return;
        r = ZSTD_decompress_usingDDict(c, b + dn, cap, s, n, dd); T(r);
        r = ZSTD_decompress_usingDDict(c, b + dn, cap, s, n, dd); T(r);
        keepdd(dd);
        break; }
    case 4: {   /* refPrefix, dst right after */
        unsigned char* const b = (unsigned char*)u_buf(dn + cap);
        if (dn) memcpy(b, dict, dn);
        r = ZSTD_DCtx_refPrefix(c, b, dn); T(r);
        r = ZSTD_decompressDCtx(c, b + dn, cap, s, n); T(r);
        break; }
    case 5: {   /* stream into memory right after the context's stream buffer */
        ZSTD_inBuffer in; ZSTD_outBuffer out;
        in.src = s; in.size = n; in.pos = 0;
        out.dst = u_buf(1); out.size = 0; out.pos = 0;
        r = ZSTD_decompressStream(c, &out, &in); T(r);
        dst = hp_top(cap);
        out.dst = dst; out.size = cap; out.pos = 0;
        r = ZSTD_decompressStream(c, &out, &in); T(r); T(in.pos); T(out.pos);
        TH(dst, cap);
        break; }
    case 6: {   /* dst right BEFORE a dictionary */
        unsigned char* const b = (unsigned char*)u_buf(dn + cap);
        if (dn) memcpy(b + cap, dict, dn);
        r = ZSTD_decompress_usingDict(c, b, cap, s, n, b + cap, dn); T(r);
        break; }
    }
}

static void overlap(ZSTD_DCtx* c, unsigned how)
{
    size_t n, content; const unsigned char* const s = src_of(how >> 6, &n, &content);
    size_t const cap = pick_cap(rd8(), content);
    size_t const margin = (how & 8) ? ZSTD_decompressionMargin(s, n) : (size_t)rd16();
    size_t const span = (ZSTD_isError(margin) ? 0 : margin) + (cap > n ? cap : n) + 64;
    unsigned char* const b = (unsigned char*)u_buf(span);
    size_t r;
    unsigned const place = how & 3;
    unsigned char* in = b, *out = b;
    switch (place) {
    case 0: in = b + span - n; break;                      /* the documented in-place layout */
    case 1: in = b + (cap < span ? (rd16() % (span - n + 1)) : 0); break;   /* src anywhere */
    case 2: out = b + (rd16() % (span - cap + 1)); in = b; break;           /* dst anywhere */
    default: in = b + span - n; out = in > b + rd8() ? in - cap : b; if (out < b) out = b; break;
    }
    if (n) memmove(in, s, n);
    if (how & 4) { r = ZSTD_decompressDCtx(c, out, cap, in, n); T(r); }
    else { ZSTD_inBuffer i; ZSTD_outBuffer o; i.src = in; i.size = n; i.pos = 0; o.dst = out; o.size = cap; o.pos = 0;
           r = ZSTD_decompressStream(c, &o, &i); T(r); T(i.pos); T(o.pos); }
}

void drv_run(const job_t* job)
{
    int i; unsigned cur = 0, nops = 0;
    nKeep = 0; J = job; sp = job->script; se = job->script + job->scriptLen;
    memset(C, 0, sizeof C); memset(D, 0, sizeof D); memset(srcU, 0, sizeof srcU); memset(dictU, 0, sizeof dictU);
    memset(&SI, 0, sizeof SI); memset(&SO, 0, sizeof SO); sBlob = 0; siN = 0; blPos = blOut = 0; blDst = NULL; blCap = 0;
    make_ctx(0, rd8());
    while (sp < se && nops++ < 48) {
        unsigned const op = rd8();
        ZSTD_DCtx* const c = C[cur];
        size_t r;
        if (!c) break;   /* no context: the allocation failed */
        if (drv_arena_low()) break;
        switch (op % 26) {
        case 0: {   /* one-shot */
            size_t n, content; const unsigned char* const s = src_of(rd8(), &n, &content);
            size_t const cap0 = pick_cap(rd8(), content);
            unsigned const fl = rd8();
            size_t const cap = (fl & 8) ? ((size_t)130 * 131072 + rd16()) : (fl & 4) ? ((size_t)18 << 20) : cap0;   /* enough for more than 16 MiB of history; or just enough */
            unsigned char* const dst = (cap == 0 && (fl & 1)) ? NULL : (unsigned char*)u_buf(cap);
            size_t const sn = (fl & 2) ? rd16() % (n + 1) : n;
            r = ZSTD_decompressDCtx(c, dst, cap, s, sn); T(r);
            break; }
        case 1: {
            size_t n, content; const unsigned char* const s = src_of(rd8(), &n, &content);
            size_t const cap = pick_cap(rd8(), content);
            unsigned char* const dst = (unsigned char*)u_buf(cap);
            r = ZSTD_decompress(dst, cap, s, n); T(r);
            break; }
        case 2: {
            size_t n, content, dn; const unsigned char* const s = src_of(rd8(), &n, &content);
            const unsigned char* const d = dict_of(rd8(), &dn);
            size_t const cap = pick_cap(rd8(), content);
            unsigned char* const dst = (unsigned char*)u_buf(cap);
            r = ZSTD_decompress_usingDict(c, dst, cap, s, n, d, dn); T(r);
            break; }
        case 3: {
            size_t n, content; const unsigned char* const s = src_of(rd8(), &n, &content);
            size_t const cap = pick_cap(rd8(), content);
            unsigned char* const dst = (unsigned char*)u_buf(cap);
            r = ZSTD_decompress_usingDDict(c, dst, cap, s, n, D[rd8() % NDD]); T(r);
            break; }
        case 4: {   /* a new stream's buffers */
            size_t n, content; unsigned const b = rd8() % NBLOB;
            SI.src = src_of(b, &n, &content); SI.size = 0; SI.pos = 0; siN = n;
            SO.dst = u_buf(BIGOUT); SO.size = 0; SO.pos = 0;
            ZSTD_DCtx_setParameter(c, ZSTD_d_stableOutBuffer, 0);
            break; }
        case 5: op_stream(c); break;
        case 6: {   /* set a parameter */
            unsigned const p = rd8(); int v = (int)rd32();
            static const int ps[] = { ZSTD_d_windowLogMax, ZSTD_d_format, ZSTD_d_stableOutBuffer, ZSTD_d_forceIgnoreChecksum,
                                      ZSTD_d_refMultipleDDicts, ZSTD_d_disableHuffmanAssembly, ZSTD_d_maxBlockSize, 999 };
            if (!(p & 128)) v = (p & 64) ? v & 1 : 10 + (v & 15);
            r = ZSTD_DCtx_setParameter(c, (ZSTD_dParameter)ps[p & 7], v); T(r);
            break; }
        case 7: {   /* reset */
            unsigned const k = rd8() % 5;
            r = ZSTD_DCtx_reset(c, (ZSTD_ResetDirective)k); T(r);
            break; }
        case 8: {   /* dictionaries on the context */
            size_t dn; unsigned const k = rd8(); const unsigned char* const d = dict_of(rd8(), &dn);
            switch (k % 8) {
            case 0: r = ZSTD_DCtx_loadDictionary(c, d, dn); break;
            case 1: r = ZSTD_DCtx_loadDictionary_byReference(c, d, dn); break;
            case 2: r = ZSTD_DCtx_loadDictionary_advanced(c, d, dn, ZSTD_dlm_byCopy, (ZSTD_dictContentType_e)(k >> 3 & 3)); break;
            case 3: r = ZSTD_DCtx_refPrefix(c, d, dn); break;
            case 4: r = ZSTD_DCtx_refPrefix_advanced(c, d, dn, (ZSTD_dictContentType_e)(k >> 3 & 3)); break;
            case 5: r = ZSTD_DCtx_refDDict(c, D[(k >> 3) % NDD]); break;
            case 6: r = ZSTD_DCtx_loadDictionary(c, NULL, 0); break;
            default: r = ZSTD_DCtx_refDDict(c, NULL); break;
            }
            T(r);
            break; }
        case 9: {   /* make a DDict */
            size_t dn; unsigned const k = rd8(); const unsigned char* const d = dict_of(rd8(), &dn);
            unsigned const i2 = (k >> 3) % NDD;
            if (D[i2]) break;
            dStatic[i2] = 0;
            switch (k % 8) {
            default: D[i2] = ZSTD_createDDict(d, dn); break;
            case 1: D[i2] = ZSTD_createDDict_byReference(d, dn); break;
            case 2: D[i2] = mk_ddict(d, dn, ZSTD_dlm_byCopy, (ZSTD_dictContentType_e)(k >> 6), &CM); break;
            case 3: D[i2] = mk_ddict(d, dn, ZSTD_dlm_byRef, (ZSTD_dictContentType_e)(k >> 6), &CM); break;
            case 4: D[i2] = mk_ddict(d, dn, ZSTD_dlm_byCopy, ZSTD_dct_auto, &CMBAD); break;
            case 5: D[i2] = ZSTD_createDDict(NULL, 0); break;
            case 6: D[i2] = ZSTD_createDDict(d, 0); break;
            case 7: {   size_t const n = ZSTD_estimateDDictSize(dn, ZSTD_dlm_byCopy);
                        void* const w = u_buf_nofill(n);
                        memset(w, 0x5A, n);   /* the caller's bytes: not 0, so that clearing them shows */
                        D[i2] = ZSTD_initStaticDDict(w, n, d, dn, ZSTD_dlm_byCopy, ZSTD_dct_auto); dStatic[i2] = 1; break; }
            }
            T(nptr(D[i2])); dump_ddict(D[i2]);
            if (D[i2]) { T(ZSTD_getDictID_fromDDict(D[i2])); T(ZSTD_sizeof_DDict(D[i2])); }
            break; }
        case 10: {  /* the DDict accessors (DDicts live to the end of the run: contexts may reference them) */
            unsigned const k = rd8() % NDD;
            if (D[k]) { T(ZSTD_getDictID_fromDDict(D[k])); T(ZSTD_sizeof_DDict(D[k])); }
            {   size_t dn; const unsigned char* const d = dict_of(rd8(), &dn); unsigned const m = rd8(); T(ZSTD_getDictID_fromDict(d, dn));
                if ((m & 128) && dn >= 8 && dn <= (1u << 15)) {   /* 20 more dictIDs in the DDict set: it grows */
                    unsigned i2;
                    for (i2 = 0; i2 < 20; i2++) {
                        unsigned char* const b = (unsigned char*)u_buf_nofill(dn);
                        ZSTD_DDict* dd;
                        memcpy(b, d, dn); b[4] = (unsigned char)(b[4] + 1 + i2);
                        dd = ZSTD_createDDict_byReference(b, dn);
                        if (dd) { T(ZSTD_DCtx_refDDict(c, dd)); keepdd(dd); }
                    } } }
            break; }
        case 11: {  /* copy, or switch context */
            unsigned const k = rd8();
            if (k & 1) {
                if (!C[1]) make_ctx(1, k >> 1);
                /* the copy shares what the source owns (freeing both would be the caller's double free), and copies streamStage
                 * but not the stream buffers after it: zstd.h gives ZSTD_copyDCtx for bufferless decoding */
                if (C[0] && C[1] && C[0]->streamStage == zdss_init && !C[0]->ddictLocal && !C[0]->ddictSet && !C[1]->ddictLocal && !C[1]->ddictSet
                    && !cStatic[0] && !cStatic[1] && C[0]->customMem.customAlloc == C[1]->customMem.customAlloc) {
                    ZSTD_copyDCtx(C[1], C[0]); began[1] = began[0]; dump_dctx(C[1]);
                } }
            else if (C[1]) cur ^= 1;
            break; }
        case 12: {  /* a new context */
            unsigned const k = rd8();
            free_ctx((int)cur);
            make_ctx((int)cur, k);
            break; }
        case 13: {  /* frame information */
            size_t n, content; const unsigned char* const s = src_of(rd8(), &n, &content);
            size_t const sn = (rd8() & 1) ? rd16() % (n + 1) : n;
            info(s, sn);
            break; }
        case 14: {
            size_t n, content, dn; const unsigned char* d; unsigned const k = rd8() % 6;
            switch (k) {
            default: r = ZSTD_initDStream(c); break;
            case 1: d = dict_of(rd8(), &dn); r = ZSTD_initDStream_usingDict(c, d, dn); break;
            case 2: r = ZSTD_initDStream_usingDDict(c, D[rd8() % NDD]); break;
            case 3: r = ZSTD_resetDStream(c); break;
            case 4: r = ZSTD_DCtx_setMaxWindowSize(c, (size_t)rd32()); break;
            case 5: r = ZSTD_DCtx_setFormat(c, (ZSTD_format_e)(rd8() % 3)); break;
            }
            T(r); (void)n; (void)content;
            break; }
        case 15: {  /* bufferless: begin */
            size_t dn; const unsigned char* d; unsigned const k = rd8();
            switch (k % 4) {
            default: r = ZSTD_decompressBegin(c); break;
            case 1: d = dict_of(rd8(), &dn); r = ZSTD_decompressBegin_usingDict(c, d, dn); break;
            case 2: r = ZSTD_decompressBegin_usingDDict(c, D[rd8() % NDD]); break;
            case 3: r = ZSTD_decompressBegin_usingDict(c, NULL, 0); break;
            }
            T(r); began[cur] = 1;
            blPos = 0; blOut = 0; blCap = pick_cap(rd8(), BIGOUT / 2); blDst = (unsigned char*)u_buf(blCap);
            sBlob = (int)(rd8() % NBLOB);
            break; }
        case 16: {  /* bufferless: steps */
            if (!began[cur]) { began[cur] = 1; T(ZSTD_decompressBegin(c)); }
            size_t n, content; const unsigned char* const s = src_of((unsigned)sBlob, &n, &content);
            unsigned const steps = 1 + rd8() % 32, fl = rd8(); unsigned k;
            if (blPos > n) blPos = n;   /* the script changed blob */
            if (!blDst) { blCap = pick_cap(rd8(), BIGOUT / 2); blDst = (unsigned char*)u_buf(blCap); blOut = 0; }
            for (k = 0; k < steps; k++) {
                size_t const want = ZSTD_nextSrcSizeToDecompress(c);
                size_t give = want;
                T(want); T(ZSTD_nextInputType(c));
                if (want == 0) break;   /* the frame is over: decoding on would read an empty src (the caller's error) */
                if (c->stage == ZSTDds_getFrameHeaderSize && c->format == ZSTD_f_zstd1 && want < 4) break;   /* the format changed since Begin: upstream's assert(srcSize >= ZSTD_FRAMEIDSIZE) */
                if (want > n - blPos) { if (fl & 1) give = n - blPos; else break; }
                if (fl & 2) { /* a jump in the output: not contiguous */
                    unsigned const j = rd8();
                    if (j < 16 && blOut + j < blCap) blOut += j;
                }
                {   size_t const room = (fl & 4) ? (blCap - blOut < 4096 ? blCap - blOut : 4096) : blCap - blOut;
#if DEBUGLEVEL >= 1
                    /* a block call on the context left a frame's compressed block to go on with: ZSTD_decompressContinue asserts
                     * isFrameDecompression.  The same test on both sides; the input is saved. */
                    if ((c->stage == ZSTDds_decompressBlock || c->stage == ZSTDds_decompressLastBlock) && c->bType == bt_compressed && c->isFrameDecompression != 1) { T(0xA55E8); drv_note_stop(); break; }
#endif
                    r = ZSTD_decompressContinue(c, blDst ? blDst + blOut : NULL, room, s + blPos, give); T(r);
                    if (ZSTD_isError(r)) { if (!(fl & 8)) break; continue; }
                    blOut += r; blPos += give; }
            }
            break; }
        case 17: {  /* block level */
            if (!began[cur]) { began[cur] = 1; T(ZSTD_decompressBegin(c)); }
            size_t n, content; const unsigned char* const s = src_of(rd8(), &n, &content);
            size_t const off = rd16() % (n + 1), len = (rd8() & 1) ? n - off : rd16() % (n - off + 1);
            size_t const cap = pick_cap(rd8(), content);
            unsigned char* const dst = (unsigned char*)u_buf(cap);
            r = ZSTD_decompressBlock(c, dst, cap, s + off, len); T(r);
            if (!ZSTD_isError(r) && r < cap && (rd8() & 1)) {
                r = ZSTD_decompressBlock(c, dst + r, cap - r, s + off, len); T(r);
            }
            break; }
        case 18: {  /* insert a block */
            if (!began[cur]) { began[cur] = 1; T(ZSTD_decompressBegin(c)); }
            unsigned const k = rd8(); unsigned char* const b = (unsigned char*)u_buf(64 + k);
            r = ZSTD_insertBlock(c, b, k); T(r);
            break; }
        case 19: adjacent(c, rd8()); break;
#ifndef DRV_VERIFIED
        case 20: overlap(c, rd8()); break;   /* the verified configuration assumes separate objects (GP_INPLACE) */
#else
        case 20: rd8(); break;
#endif
        case 21: sizes(c); break;
        case 22: {  /* one-shot on a part of a blob: stream interleaving */
            size_t n, content; const unsigned char* const s = src_of(rd8(), &n, &content);
            size_t const cap = pick_cap(rd8(), content);
            unsigned char* const dst = (unsigned char*)u_buf(cap);
            size_t const off = rd16() % (n + 1);
            r = ZSTD_decompressDCtx(c, dst, cap, s + off, n - off); T(r);
            break; }
        case 23: {  /* the output position or buffer of a stream changes */
            unsigned const k = rd8();
            if (k & 1) { unsigned const d = rd8(); if (SO.pos >= d) SO.pos -= d; }
            if (k & 2) { SO.dst = u_buf(BIGOUT); }
            if (k & 4) { size_t n, content; unsigned const b = rd8() % NBLOB; SI.src = src_of(b, &n, &content); SI.pos = 0; SI.size = 0; siN = n; }
            if (k & 8) { SO.size = SO.pos = 0; }
            break; }
        case 24: {  /* a stable output buffer of a fixed size */
            size_t n, content; unsigned const b = rd8() % NBLOB; (void)src_of(b, &n, &content);
            {   size_t const cap = pick_cap(rd8(), content);
                SI.src = srcU[b]; SI.size = 0; SI.pos = 0; siN = n;
                SO.dst = u_buf(BIGOUT); SO.size = cap; SO.pos = 0;
                r = ZSTD_DCtx_setParameter(c, ZSTD_d_stableOutBuffer, 1); T(r); }
            break; }
        default: {  /* stream one whole blob, chunked; then a hard finish */
            size_t n, content; unsigned const b = rd8() % NBLOB; const unsigned char* const s = src_of(b, &n, &content);
            size_t const cap = pick_cap(rd8(), content), chunk = 1 + rd16();
            unsigned char* const dst = (unsigned char*)u_buf(cap);
            ZSTD_inBuffer in; ZSTD_outBuffer out; unsigned k;
            in.src = s; in.size = 0; in.pos = 0; out.dst = dst; out.size = cap; out.pos = 0;
            for (k = 0; k < 4096; k++) {
                in.size = in.pos + chunk > n ? n : in.pos + chunk;
                r = ZSTD_decompressStream(c, &out, &in);
               
                T(r); T(in.pos); T(out.pos);
                if (ZSTD_isError(r) || (in.pos == n && (r == 0 || out.pos == cap))) break;
            }
            break; }
        }
        if (op % 26 == 7 || op % 26 == 8 || op % 26 == 14 || op % 26 == 19) began[cur] = 0;
        T(0xABCD00 + op % 26);
        dump_dctx(C[0]); if (C[1]) dump_dctx(C[1]);
        u_touch(SO.dst); u_touch(blDst);
        u_dump(__LINE__);
    }
    /* the last look, then every object is released */
    for (i = 0; i < NCTX; i++) if (C[i]) { sizes(C[i]); free_ctx(i); }
    for (i = 0; i < NDD; i++) if (D[i] && !dStatic[i]) free_dd(i);
    while (nKeep) T(ZSTD_freeDDict(keep[--nKeep]));
    u_dump_all(__LINE__);
}
