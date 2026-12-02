/* Differential harness: the interface between the main program and the per-side driver (drv.c, compiled once against
 * each tree; the second copy's defined symbols are renamed P_*).  Every observation is one (line, value) trace entry. */
#ifndef DRVAPI_H
#define DRVAPI_H
#include <stddef.h>
#include <stdint.h>
#define NBLOB 4
#define NDICT 4
typedef struct { const uint8_t* p; size_t n; size_t content; } blob_t;
typedef struct {
    const uint8_t* script; size_t scriptLen;
    blob_t blobs[NBLOB]; blob_t dicts[NDICT];
    uint32_t failAt;    /* the allocation call that fails (1-based), 0: none */
    uint32_t flags;     /* FL_* */
} job_t;
int drv_static_guard(void);
void* gp_ws_alloc(void* o, size_t n);
void gp_ws_free(void* o, void* p);
#define FL_ZEROFILL 1u  /* fresh allocations hold 0, not the position pattern */
void drv_note_stop(void);          /* a guard fired: this input is saved for checking */
void tr(unsigned line, uint64_t v);
void trh(unsigned line, const void* p, size_t n);
void* gp_custom_alloc(void* opaque, size_t n);
void  gp_custom_free(void* opaque, void* p);
void* u_buf(size_t n);             /* caller's buffer: pattern-filled, ASan guards around, hashed by u_dump */
void* u_buf_nofill(size_t n);
void* u_ws(size_t n);              /* a static context's workspace: holds pointers to each side's statics, so compared field by field */
void  u_touch(const void* p);       /* this buffer may have changed */
void  u_dump(unsigned line);       /* hash the caller's buffers that may have changed */
void  u_dump_all(unsigned line);   /* hash every caller buffer */
unsigned char* hp_top(size_t n);   /* a caller's buffer exactly at the allocator's top (dst adjacent to the last block) */
size_t blk_size_of(const void* p);  /* the size of the block p points into, 0 outside */
uint64_t nptr(const void* p);      /* normalised: 0 NULL, 1 outside the arena, else (block id, offset) */
void drv_run(const job_t* job);
#endif
int drv_arena_low(void);
