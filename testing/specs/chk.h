/* never-written bytes, natively: MemorySanitizer, with a memcpy and memmove that check their source, as CompCert's byte copies do */
#ifndef GP_CHK_H
#define GP_CHK_H
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <limits.h>
#include <stddef.h>
#include <string.h>
#include <sanitizer/msan_interface.h>
#define ZSTD_DEPS_COMMON
static inline void* gp_chk_cpy(void* d, const void* s, size_t n) { if (n) __msan_check_mem_is_initialized(s, n); return memcpy(d, s, n); }
static inline void* gp_chk_mov(void* d, const void* s, size_t n) { if (n) __msan_check_mem_is_initialized(s, n); return memmove(d, s, n); }
#define ZSTD_memcpy(d,s,l) gp_chk_cpy((d),(s),(l))
#define ZSTD_memmove(d,s,l) gp_chk_mov((d),(s),(l))
#define ZSTD_memset(p,v,l) memset((p),(v),(l))
#endif
