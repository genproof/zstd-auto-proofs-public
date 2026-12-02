/* Differential fuzzing of two zstd builds in one process: both run the same script (drv.c) in the same fixed-address
 * arena, one after the other, so that pointers, and so pointer-dependent decisions, are the same; every return value,
 * position, allocator call, trace hook, context field and caller buffer is compared.  A difference aborts. */
#define ZSTD_STATIC_LINKING_ONLY
#define ZDICT_STATIC_LINKING_ONLY
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <setjmp.h>
#include "zstd.h"
#include "zdict.h"
#include "drvapi.h"

#if defined(__has_feature)
# if __has_feature(address_sanitizer)
#  define ASAN 1
# endif
#endif
#ifdef __SANITIZE_ADDRESS__
# define ASAN 1
#endif
#ifdef ASAN
# include <sanitizer/asan_interface.h>
# define POISON(p, n) __asan_poison_memory_region((p), (n))
# define UNPOISON(p, n) __asan_unpoison_memory_region((p), (n))
#else
# define POISON(p, n) ((void)0)
# define UNPOISON(p, n) ((void)0)
#endif
#define NOSAN __attribute__((no_sanitize("address", "undefined")))

/* ---- the trace ---- */
#define TRMAX (1u << 18)
typedef struct { uint32_t line[TRMAX]; uint64_t val[TRMAX]; uint8_t mask[TRMAX]; size_t n; size_t stop; int stopped; } trace_t;
static trace_t TA, TB; static trace_t* cur; static int nextMask;
void tr(unsigned line, uint64_t v)
{
    trace_t* const t = cur;
    if (t->n < TRMAX) { t->line[t->n] = line; t->val[t->n] = v; t->mask[t->n] = (uint8_t)nextMask; t->n++; }
    nextMask = 0;
}
/* The fixes-on lane: the patched side reports a documented fix the moment it changes something (hits9.py).
 * k < 10: only the value returned next differs, and that one entry is not compared; else the comparison ends there.
 * GP_NOSTOP=k: trigger k is counted but changes nothing, so that the fix's effect shows as a difference. */
unsigned long long hits[64]; static int noStop = -1;
int gp_byCopy;   /* hits.py: previousDstEnd is the end of a DDict made by copy */
static int hitLog;   /* GP_HITLOG: each trigger as it fires, with the trace entry */
void gp_hit(int k)
{
    hits[k & 63]++;
    if (hitLog) fprintf(stderr, "hit %d at entry %zu\n", k, cur->n);
    if (k == noStop) return;
    if (k < 10) nextMask = 1;
    else if (cur->stop == (size_t)-1) cur->stop = cur->n;
}
NOSAN static uint64_t hash(const void* p, size_t n)
{
    const uint8_t* b = (const uint8_t*)p; uint64_t h = 0x9E3779B97F4A7C15ull ^ n;
    while (n >= 8) { uint64_t x; memcpy(&x, b, 8); h = (h ^ x) * 0xff51afd7ed558ccdull; h ^= h >> 29; b += 8; n -= 8; }
    while (n) { h = (h ^ *b++) * 0xc4ceb9fe1a85ec53ull; n--; }
    return h;
}
void trh(unsigned line, const void* p, size_t n) { tr(line, hash(p, n)); }

/* ---- the arena ---- */
#define ABASE ((unsigned char*)0x200000000000ull)
#define HEAP_SIZE (192u << 20)
#define USER_SIZE (192u << 20)
#define ASIZE ((size_t)HEAP_SIZE + USER_SIZE)
#define RZ 64
#define MAXBLK 4096
typedef struct { unsigned char* p; size_t n; int kind; int live; } blk_t;   /* kind: 0 malloc 1 calloc 2 custom 3 user */
static blk_t blk[MAXBLK]; static unsigned nblk;
static unsigned char* heapTop; static unsigned char* userTop; static unsigned char* lastEnd;
static int active; static uint32_t allocCalls, failAt; static uint32_t jobFlags;
static unsigned char dirty[MAXBLK];
#define T(x) tr(__LINE__, (uint64_t)(x))

NOSAN static void fill(unsigned char* p, size_t n)
{
    {   uint64_t x = (uint64_t)(nblk + 1) * 0x9E3779B97F4A7C15ull + 0x1234567; size_t i;   /* by allocation number: the pattern must not depend on sizes of earlier blocks */
        for (i = 0; i + 8 <= n; i += 8) { uint64_t y; x ^= x << 13; x ^= x >> 7; x ^= x << 17; y = x; memcpy(p + i, &y, 8); }
        for (; i < n; i++) p[i] = (unsigned char)(x >> (8 * (i & 7)));
    }
}
static void arena_reset(void)
{
    UNPOISON(ABASE, heapTop - ABASE);
    UNPOISON(ABASE + HEAP_SIZE, userTop - (ABASE + HEAP_SIZE));
    heapTop = ABASE + 4096; userTop = ABASE + HEAP_SIZE + 4096; lastEnd = heapTop; nblk = 0; allocCalls = 0;
    memset(dirty, 0, sizeof dirty);
}
static unsigned char* bump(size_t n)
{
    unsigned char* const p = (unsigned char*)(((uintptr_t)heapTop + 63) & ~(uintptr_t)63);
    if (n > HEAP_SIZE - (size_t)(p - ABASE) - 4 * RZ) return NULL;
    lastEnd = p + n;
    heapTop = p + n + RZ;
    POISON(p + n, RZ);
    return p;
}
static int qpCalloc;
/* With the default allocator the patch clears two blocks that upstream leaves as malloc did, and the bytes read from them are
 * then 0, one of the values upstream can read.  Upstream's side marks those two allocations (mark.py) and gets the same 0:
 * only those two, and only from malloc.  A custom allocator's block keeps its canary on both sides, compared exactly. */
static int zeroNext;
void gp_zero_next(void) { zeroNext = 1; }
static void* heap_alloc(size_t n, int kind)
{
    unsigned char* p;
    int const qp = qpCalloc;   /* QuickProof's calloc: it clears the block itself */
    int const z = zeroNext;
    qpCalloc = 0; zeroNext = 0;
    allocCalls++;
    T(kind); T(n);
    if (allocCalls == failAt || nblk >= MAXBLK) { T(0); return NULL; }
    p = bump(n);
    if (!p) { T(1); return NULL; }
    fill(p, n);
    if ((kind == 1 && !qp) || (z && kind == 0) || (jobFlags & FL_ZEROFILL)) memset(p, 0, n);   /* FL_ZEROFILL: heap only, the caller's buffers keep their canaries */
    blk[nblk].p = p; blk[nblk].n = n; blk[nblk].kind = kind; blk[nblk].live = 1; nblk++;
    return p;
}
static void heap_free(void* v, int kind)
{
    unsigned i;
    T(0xF0 + kind); T(nptr(v));
    if (!v) return;
    for (i = nblk; i-- > 0;) if (blk[i].p == v) {
        if (!blk[i].live) { fprintf(stderr, "double free of block %u\n", i); abort(); }
        blk[i].live = 0; POISON(blk[i].p, blk[i].n); return; }
    fprintf(stderr, "free of an unknown pointer %p\n", v); abort();
}
void* gp_malloc(size_t n) { return active ? heap_alloc(n, 0) : malloc(n); }
void* gp_memcpy(void* d, const void* s, size_t n) { return memmove(d, s, n); }   /* build.sh */
void* gp_calloc(size_t a, size_t b) { return active ? heap_alloc(a * b, 1) : calloc(a, b); }
/* the malloc inside QuickProof's calloc (build.sh): to the code it is a calloc, on both sides */
void* gp_qp_malloc(size_t n) { if (!active) return malloc(n); qpCalloc = 1; return heap_alloc(n, 1); }
void  gp_free(void* p) { if (active) heap_free(p, 0); else free(p); }
void* gp_custom_alloc(void* o, size_t n) { T((uint64_t)(uintptr_t)o); return heap_alloc(n, 2); }
void  gp_custom_free(void* o, void* p) { T((uint64_t)(uintptr_t)o); heap_free(p, 2); }

static void* user_alloc(size_t n, int doFill)
{
    unsigned char* const p = (unsigned char*)(((uintptr_t)userTop + RZ + 63) & ~(uintptr_t)63);
    if (nblk >= MAXBLK || n > USER_SIZE - (size_t)(p - (ABASE + HEAP_SIZE)) - 4 * RZ) { fprintf(stderr, "user arena full\n"); abort(); }
    POISON(userTop, p - userTop);
    userTop = p + n;
    POISON(p + n, RZ); userTop += RZ;
    if (doFill) fill(p, n);
    blk[nblk].p = p; blk[nblk].n = n; blk[nblk].kind = 3; blk[nblk].live = 1; dirty[nblk] = 1; nblk++;
    return p;
}
/* the arenas are nearly used up: the script ends here, on both sides.  A harness limit must not look like a finding */
int drv_arena_low(void)
{
    return nblk + 64 >= MAXBLK
        || (size_t)(userTop - (ABASE + HEAP_SIZE)) + (48u << 20) > USER_SIZE
        || (size_t)(heapTop - ABASE) + (48u << 20) > HEAP_SIZE;
}
void* u_buf(size_t n) { return user_alloc(n, 1); }
void* u_buf_nofill(size_t n) { return user_alloc(n, 0); }
void* u_ws(size_t n) { void* const p = user_alloc(n, 0); blk[nblk - 1].kind = 4; return p; }
unsigned char* hp_top(size_t n)
{
    unsigned char* const p = lastEnd;   /* no alignment: exactly after the last block */
    UNPOISON(p, RZ + 64);
    if ((size_t)(p - ABASE) + n + 4 * RZ > HEAP_SIZE) { fprintf(stderr, "heap full\n"); abort(); }
    heapTop = p + n + RZ; lastEnd = p + n;
    UNPOISON(p, n);
    fill(p, n);
    POISON(p + n, RZ);
    blk[nblk].p = p; blk[nblk].n = n; blk[nblk].kind = 3; blk[nblk].live = 1; dirty[nblk] = 1; nblk++;
    return p;
}
void u_touch(const void* v) { unsigned i; if (v) for (i = nblk; i-- > 0;) if (blk[i].kind == 3 && blk[i].p == v) { dirty[i] = 1; return; } }
void u_dump(unsigned line)
{   unsigned i;
    for (i = 0; i < nblk; i++) if (blk[i].kind == 3 && dirty[i]) { dirty[i] = 0; trh(line, blk[i].p, blk[i].n); } }
void u_dump_all(unsigned line) { unsigned i; for (i = 0; i < nblk; i++) if (blk[i].kind == 3) trh(line, blk[i].p, blk[i].n); }
size_t blk_size_of(const void* v)
{
    const unsigned char* const p = (const unsigned char*)v; unsigned i;
    for (i = nblk; i-- > 0;) if (p >= blk[i].p && p <= blk[i].p + blk[i].n) return blk[i].n;
    return 0;
}
uint64_t nptr(const void* v)
{
    const unsigned char* const p = (const unsigned char*)v;
    unsigned i;
    if (!p) return 0;
    if (p < ABASE || p >= ABASE + ASIZE) return 1;
    for (i = nblk; i-- > 0;) if (p >= blk[i].p && p <= blk[i].p + blk[i].n) return ((uint64_t)(i + 1) << 40) | (uint64_t)(p - blk[i].p);
    return 2 + (uint64_t)(p - ABASE);
}

/* ---- the sides ---- */
extern void drv_run(const job_t*); extern void P_drv_run(const job_t*);
/* The guard.  ZSTD_initStaticDCtx never sets customMem, so in a static context it is the caller's workspace bytes, and upstream
 * calls them as an allocator when it creates a dictionary or the DDict set (zstd.h, Limitation 1): undefined behaviour, on both
 * sides.  With a non-zero workspace the driver puts these two functions in exactly those bytes.  The side that calls one writes
 * a trace entry and ends there; the sides are then compared as ever, so a guard that fires on one side only is a difference.
 * GP_NO_STATIC_GUARD=1 leaves the plain pattern, and the real crash; GP_ONLY=A or B runs one side alone. */
static jmp_buf stopJmp; static int guardOff, onlySide; static const char* stopDir; static unsigned long stopped, stoppedRuns;
int drv_static_guard(void) { return !guardOff; }
static void ws_stop(void) { tr(__LINE__, 0x57A71C); cur->stopped = 1; active = 0; longjmp(stopJmp, 1); }
void* gp_ws_alloc(void* o, size_t n) { (void)o; (void)n; ws_stop(); return NULL; }
void gp_ws_free(void* o, void* p) { (void)o; (void)p; ws_stop(); }
void drv_note_stop(void) { cur->stopped = 1; }
static void run_side(trace_t* t, void (*fn)(const job_t*), const job_t* j)
{
    cur = t; t->n = 0; t->stop = (size_t)-1; t->stopped = 0; nextMask = 0; gp_byCopy = 0;
    arena_reset();
    active = 1; failAt = j->failAt; jobFlags = j->flags;
    if (!setjmp(stopJmp)) fn(j);
    active = 0;
}
static void save_stop(const uint8_t* d, size_t n)
{
    uint64_t h = 1469598103934665603ull; size_t i; char name[4096]; FILE* f;
    stopped++;
    if (!stopDir) return;
    for (i = 0; i < n; i++) h = (h ^ d[i]) * 1099511628211ull;
    snprintf(name, sizeof name, "%s/%016llx", stopDir, (unsigned long long)h);
    f = fopen(name, "wb"); if (f) { fwrite(d, 1, n, f); fclose(f); }
}
static int getenv_verbose;
static void report(const trace_t* a, const trace_t* b, size_t i)
{
    size_t k;
    fprintf(stderr, "DIFFERENCE at entry %zu of %zu/%zu\n", i, a->n, b->n);
    for (k = i > 12 ? i - 12 : 0; k < i + 6 && (k < a->n || k < b->n); k++)
        fprintf(stderr, "  %c %6zu  A line %5u %016llx   B line %5u %016llx\n", k == i ? '>' : ' ', k,
                k < a->n ? a->line[k] : 0, k < a->n ? (unsigned long long)a->val[k] : 0,
                k < b->n ? b->line[k] : 0, k < b->n ? (unsigned long long)b->val[k] : 0);
}
static size_t compare(void)
{
    size_t const stop = TB.stop;
    size_t const n = TA.n < TB.n ? TA.n : TB.n;
    size_t i;
    for (i = 0; i < n; i++) {
        if (i >= stop) return (size_t)-1;
        if (TA.line[i] != TB.line[i]) return i;
        if (!TB.mask[i] && TA.val[i] != TB.val[i]) return i;
    }
    if (stop != (size_t)-1 && stop >= n) return (size_t)-1;
    return TA.n == TB.n ? (size_t)-1 : n;
}

/* ---- frames ---- */
static ZSTD_CCtx* cc;
#define MAXC (320u << 10)
static uint8_t content[MAXC], blobbuf[NBLOB][(MAXC * 2) + 4096], dictbuf[NDICT][1 << 17];
static uint8_t fmtDict[4][1 << 14]; static size_t fmtDictSize[4];
static uint64_t rs; static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static void gen(const uint8_t* pl, size_t pn, size_t n, unsigned how)
{
    size_t i = 0;
    rs = 0x1234567 + how + (pn ? pl[0] * 131 + pl[pn - 1] : 0);
    while (i < n) {
        unsigned const k = (unsigned)(rnd() % 8);
        size_t len = 1 + rnd() % (how & 1 ? 40 : 4000);
        if (i + len > n) len = n - i;
        if (k == 0 && pn) { size_t j, o = rnd() % pn; for (j = 0; j < len; j++) content[i + j] = pl[(o + j) % pn]; }
        else if (k <= 2 && i > 8) { size_t const off = 1 + rnd() % (i < 100000 ? i : 100000); size_t j; if (off > i) continue;
            for (j = 0; j < len; j++) content[i + j] = content[i + j - off]; }
        else if (k == 3) memset(content + i, (int)(rnd() & 255), len);
        else { size_t j; unsigned const m = how & 2 ? 255 : 31;
            for (j = 0; j < len; j++) content[i + j] = (uint8_t)(' ' + (rnd() & rnd() & m)); }
        i += len;
    }
}
static const size_t SIZES[16] = { 0, 1, 7, 40, 200, 1000, 3000, 9000, 20000, 66000, 70000, 131072, 131073, 140000, 200000, 300000 };
static size_t mkblob(int i, const uint8_t* h, const uint8_t* pl, size_t pn, const job_t* j, size_t* contentOut)
{
    unsigned const mode = h[0], p1 = h[1], p2 = h[2], p3 = h[3];
    uint8_t* const out = blobbuf[i];
    size_t const cap = sizeof blobbuf[i];
    size_t n = 0, csize = SIZES[p3 & 15];
    int const kind = (int)(mode & 7);
    if (csize > 1000 && (p3 & 0x30)) csize = csize / 3 + (p3 >> 4) * 17;
    *contentOut = csize;
    if (kind == 0) return 0;
    if (kind == 1) {   /* the payload as it is */
        size_t const a = i == 0 ? 0 : pn / 2, m = i == 0 ? pn : pn - pn / 2;
        size_t const m2 = m > cap ? cap : m;
        memcpy(out, pl + a, m2);
        {   unsigned long long const c = ZSTD_getFrameContentSize(out, m2);
            *contentOut = (c < (1u << 20)) ? (size_t)c : 66000; }
        return m2;
    }
    gen(pl, pn, csize, p2 >> 5);
    {   int level = (int)(p1 % 25) - 5;
        size_t r;
        if (csize > 70000 && level > 6) level = 6;
        if (kind == 5) {
            ZSTD_compressBegin(cc, level > 0 ? level : 1);
            r = ZSTD_compressBlock(cc, out, cap, content, csize > ZSTD_BLOCKSIZE_MAX ? ZSTD_BLOCKSIZE_MAX : csize);
            if (ZSTD_isError(r) || r == 0) { n = 0; }
            else n = r;
        } else {
            ZSTD_CCtx_reset(cc, ZSTD_reset_session_and_parameters);
            ZSTD_CCtx_setParameter(cc, ZSTD_c_compressionLevel, level);
            if (p2 & 16) ZSTD_CCtx_setParameter(cc, ZSTD_c_windowLog, 10 + (p1 >> 5) * 2);
            ZSTD_CCtx_setParameter(cc, ZSTD_c_checksumFlag, p2 & 1);
            ZSTD_CCtx_setParameter(cc, ZSTD_c_contentSizeFlag, (p2 >> 1) & 1);
            ZSTD_CCtx_setParameter(cc, ZSTD_c_dictIDFlag, (p2 >> 3) & 1);
            if (mode & 128) ZSTD_CCtx_setParameter(cc, ZSTD_c_format, ZSTD_f_zstd1_magicless);
            if (p3 & 64) ZSTD_CCtx_setParameter(cc, ZSTD_c_targetCBlockSize, 1340);
            if (p3 & 128) ZSTD_CCtx_setParameter(cc, ZSTD_c_literalCompressionMode, ZSTD_ps_enable);
            if (kind == 3) ZSTD_CCtx_loadDictionary(cc, j->dicts[(mode >> 3) & 3].p, j->dicts[(mode >> 3) & 3].n);
            r = ZSTD_compress2(cc, out, cap / 2, content, csize);
            n = ZSTD_isError(r) ? 0 : r;
            if (kind == 4 && n) {   /* a second frame, with a skippable one around */
                ZSTD_CCtx_reset(cc, ZSTD_reset_session_only);
                memcpy(out + n, "\x50\x2a\x4d\x18\x03\x00\x00\x00xyz", 11); n += 11;
                r = ZSTD_compress2(cc, out + n, cap - n, content, csize / 2);
                if (!ZSTD_isError(r)) n += r;
                *contentOut = csize + csize / 2;
            }
            if (kind == 6 && n) {   /* a skippable frame first */
                memmove(out + 8 + (p1 & 7), out, n); memcpy(out, "\x53\x2a\x4d\x18", 4); out[4] = (uint8_t)(p1 & 7); out[5] = out[6] = out[7] = 0;
                n += 8 + (p1 & 7);
            }
        }
    }
    /* damage */
    {   unsigned const nm = (mode >> 5) & 3;
        unsigned k;
        for (k = 0; k < nm && n; k++) {
            size_t const at = pn ? ((size_t)pl[(k * 3) % pn] | (size_t)pl[(k * 3 + 1) % pn] << 8 | (size_t)pl[(k * 3 + 2) % pn] << 16) % n : 0;
            out[at] = pn ? pl[(k * 3 + 7) % pn] : 0xff;
        }
        if ((mode & 24) == 24 && kind != 3 && n) n -= (p1 * 37u) % (n < 64 ? n : 64);
    }
    return n;
}
static size_t mkdict(int i, const uint8_t* h, const uint8_t* pl, size_t pn)
{
    unsigned const mode = h[0];
    uint8_t* const out = dictbuf[i];
    size_t n = 0;
    switch (mode & 7) {
    case 0: return 0;
    case 1: n = pn > (size_t)h[1] * 128 ? (size_t)h[1] * 128 : pn; memcpy(out, pl, n); return n;
    case 2: case 3: case 4: case 5: { int const k = (int)((mode & 7) - 2); memcpy(out, fmtDict[k], fmtDictSize[k]); n = fmtDictSize[k]; break; }
    case 6: { gen(pl, pn, 1000 + (size_t)h[1] * 64, h[2]); memcpy(out, content, 1000 + (size_t)h[1] * 64); return 1000 + (size_t)h[1] * 64; }
    default: { int const k = h[2] & 3; n = fmtDictSize[k] > h[1] ? h[1] : fmtDictSize[k];
        /* a formatted dictionary cut at the end of its tables, or one byte before: the bound of ZSTD_loadDEntropy */
        if (h[3] & 1) { n = ZDICT_getDictHeaderSize(fmtDict[k], fmtDictSize[k]) - ((h[3] >> 1) & 1); }
        memcpy(out, fmtDict[k], n); return n; }
    }
    if (mode & 8) { unsigned const at = (h[1] | (unsigned)h[2] << 8) % (unsigned)n; out[at] ^= (uint8_t)(h[3] | 1); }
    if (mode & 16) n -= (size_t)h[3] % (n > 300 ? 300 : n);
    return n;
}
#define HDR 35
static void show_hits(void)
{
    int k, any = 0;
    for (k = 0; k < 64; k++) if (hits[k]) { fprintf(stderr, "%shit %d: %llu", any ? ", " : "triggers: ", k, hits[k]); any = 1; }
    if (any) fprintf(stderr, "\n");
}
int LLVMFuzzerInitialize(int* ac, char*** av)
{
    atexit(show_hits); if (getenv("GP_NOSTOP")) noStop = atoi(getenv("GP_NOSTOP"));
    hitLog = getenv("GP_HITLOG") != NULL;
    int k;
    (void)ac; (void)av;
    if (mmap(ABASE, ASIZE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0) != ABASE) { perror("mmap"); abort(); }
    heapTop = ABASE + 4096; userTop = ABASE + HEAP_SIZE + 4096;
    cc = ZSTD_createCCtx();
    for (k = 0; k < 4; k++) {   /* four formatted dictionaries with different IDs */
        static uint8_t samples[64 * 1024]; size_t sizes[64]; ZDICT_params_t p; unsigned i; size_t r;
        rs = 77 + (uint64_t)k;
        gen(NULL, 0, sizeof samples, (unsigned)k);
        memcpy(samples, content, sizeof samples);
        for (i = 0; i < 64; i++) sizes[i] = 1024;
        memset(&p, 0, sizeof p); p.compressionLevel = 3; p.dictID = 1000u + (unsigned)k * (k == 3 ? 0 : 1);
        r = ZDICT_finalizeDictionary(fmtDict[k], sizeof fmtDict[k], samples, 8192, samples, sizes, 64, p);
        if (ZDICT_isError(r)) { fprintf(stderr, "dict: %s\n", ZDICT_getErrorName(r)); abort(); }
        fmtDictSize[k] = r;
    }
    getenv_verbose = getenv("DRV_VERBOSE") != NULL;
    guardOff = getenv("GP_NO_STATIC_GUARD") != NULL;
    onlySide = getenv("GP_ONLY") ? getenv("GP_ONLY")[0] : 0;
    stopDir = getenv("GP_STOPDIR");
    return 0;
}
int LLVMFuzzerTestOneInput(const uint8_t* d, size_t n)
{
    job_t j; const uint8_t* pl; size_t pn, sl; int i;
    if (n < HDR) return 0;
    memset(&j, 0, sizeof j);
    sl = (size_t)d[0] | (size_t)(d[1] & 7) << 8;
    if (sl > n - HDR) sl = n - HDR;
    j.script = d + HDR; j.scriptLen = sl;
    pl = d + HDR + sl; pn = n - HDR - sl;
    j.failAt = d[2] & 0x80 ? d[2] & 31 : 0;
    j.flags = 0;
    for (i = 0; i < NDICT; i++) { j.dicts[i].n = mkdict(i, d + 3 + i * 4, pl, pn); j.dicts[i].p = dictbuf[i]; }
    for (i = 0; i < NBLOB; i++) { j.blobs[i].n = mkblob(i, d + 19 + i * 4, pl, pn, &j, &j.blobs[i].content); j.blobs[i].p = blobbuf[i]; }
    if (getenv("GP_DUMP")) {   /* the blobs and dictionaries of this input, for a test outside the harness */
        for (i = 0; i < NBLOB + NDICT; i++) {
            char name[4096]; FILE* f; const blob_t* const b = i < NBLOB ? &j.blobs[i] : &j.dicts[i - NBLOB];
            snprintf(name, sizeof name, "%s.%s%d", getenv("GP_DUMP"), i < NBLOB ? "blob" : "dict", i < NBLOB ? i : i - NBLOB);
            if (b->n && (f = fopen(name, "wb"))) { fwrite(b->p, 1, b->n, f); fclose(f); }
        }
    }
    if (onlySide) {   /* one side alone, no comparison: what each side does by itself */
        uint32_t a, nAlloc;
        run_side(onlySide == 'A' ? &TA : &TB, onlySide == 'A' ? drv_run : P_drv_run, &j); nAlloc = allocCalls;
        if ((d[2] & 0x60) == 0x60) for (a = 1; a <= nAlloc && a < 64; a++) { j.failAt = a; run_side(onlySide == 'A' ? &TA : &TB, onlySide == 'A' ? drv_run : P_drv_run, &j); }
        return 0;
    }
    {   size_t k; uint32_t nAlloc; int any = 0;
        run_side(&TA, drv_run, &j); nAlloc = allocCalls;
        run_side(&TB, P_drv_run, &j);
        k = compare();
        if (k != (size_t)-1) { report(&TA, &TB, k); abort(); }
        if (TA.stopped) { any = 1; stoppedRuns++; }
        if ((d[2] & 0x60) == 0x60) {   /* failure injected at every allocation call of this script */
            uint32_t a;
            for (a = 1; a <= nAlloc && a < 64; a++) {
                j.failAt = a;
                run_side(&TA, drv_run, &j);
                run_side(&TB, P_drv_run, &j);
                k = compare();
                if (k != (size_t)-1) { fprintf(stderr, "with allocation %u failing:\n", a); report(&TA, &TB, k); abort(); }
                if (TA.stopped) { any = 1; stoppedRuns++; }
            }
        }
        if (any) save_stop(d, n);
    }
    return 0;
}
