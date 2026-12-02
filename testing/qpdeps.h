/* Side B of the verified campaigns: the decoder on QuickProof's libc (quickproof/libc/libc.c), as in the verified program,
 * against upstream on glibc.  Replaces zstd_deps.h's common part. */
#ifndef QPDEPS_H
#define QPDEPS_H
#include <limits.h>
#include <stddef.h>
#include <string.h>
#define ZSTD_DEPS_COMMON
void* qp_memcpy(void* d, const void* s, size_t n);
void* qp_memmove(void* d, const void* s, size_t n);
void* qp_memset(void* d, int c, size_t n);
#define ZSTD_memcpy(d,s,l) qp_memcpy((d),(s),(l))
#define ZSTD_memmove(d,s,l) qp_memmove((d),(s),(l))
#define ZSTD_memset(p,v,l) qp_memset((p),(v),(l))
#endif
