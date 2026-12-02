/* F5, F7, F8: direct runs against one build of the decoder, printing what a caller sees */
#define ZSTD_STATIC_LINKING_ONLY
#include "zstd.h"
#include "zstd_errors.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
static const char* en(size_t r){ return ZSTD_isError(r) ? ZSTD_getErrorName(r) : "ok"; }
static void f5(void){
  unsigned char* m = mmap(0, (1ull<<32)+4096, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0);
  static const unsigned char h[8] = {0x50,0x2A,0x4D,0x18,0xFF,0xFF,0xFF,0xFF};  /* User_Data 2^32 - 1 */
  memcpy(m, h, 8);
  size_t n = 8 + 0xFFFFFFFFull, r;
  r = ZSTD_findFrameCompressedSize(m, 64);  printf("F5 cut short, 64 bytes given:    %s %zu\n", en(r), ZSTD_isError(r)?0:r);
  r = ZSTD_findFrameCompressedSize(m, n-1); printf("F5 cut short by 1 byte:          %s %zu\n", en(r), ZSTD_isError(r)?0:r);
  r = ZSTD_findFrameCompressedSize(m, n);   printf("F5 all bytes there (2^32+7):     %s %zu\n", en(r), ZSTD_isError(r)?0:r);
  { char d[8]; r = ZSTD_decompress(d, sizeof d, m, n); printf("F5 one-shot, all bytes there:    %s %zu\n", en(r), ZSTD_isError(r)?0:r); }
  m[4]=0xF7; m[5]=m[6]=m[7]=0xFF;  /* 2^32 - 9: the last size upstream accepts */
  n = 8 + 0xFFFFFFF7ull;
  r = ZSTD_findFrameCompressedSize(m, n);   printf("F5 2^32-9, all there:            %s %zu\n", en(r), ZSTD_isError(r)?0:r);
  r = ZSTD_findFrameCompressedSize(m, n-1); printf("F5 2^32-9, cut short by 1:       %s\n", en(r));
  munmap(m, (1ull<<32)+4096);
}
static void f7(void){
  /* declared 10 bytes, the raw block holds 20 */
  unsigned char f[64] = {0x28,0xB5,0x2F,0xFD,0x20,0x0A,0xA1,0x00,0x00}; unsigned i; for (i=0;i<20;i++) f[9+i]='a'+i;
  unsigned char rl[64] = {0x28,0xB5,0x2F,0xFD,0x20,0x0A,0xA3,0x00,0x00,'z'};  /* the same with an RLE block of 20 */
  size_t rooms[4] = {100, 20, 15, 10}; int k, w;
  for (w=0;w<2;w++) for (k=0;k<4;k++){ unsigned char o[128]; ZSTD_DCtx* c=ZSTD_createDCtx(); ZSTD_outBuffer ob={o,rooms[k],0}; ZSTD_inBuffer ib={w?rl:f,w?10:29,0};
    memset(o,0xEE,sizeof o); size_t r=ZSTD_decompressStream(c,&ob,&ib); unsigned t=0; for(i=0;i<sizeof o;i++) t+=o[i]!=0xEE;
    printf("F7 %s block of 20, declared 10, room %3zu: %-40s pos %zu, bytes changed %u\n", w?"RLE":"raw", rooms[k], en(r), ob.pos, t); ZSTD_freeDCtx(c);}
}
static size_t stream1(ZSTD_DCtx* c, const unsigned char* f, size_t n){ static unsigned char o[1<<16]; ZSTD_outBuffer ob={o,sizeof o,0}; ZSTD_inBuffer ib={f,n,0}; return ZSTD_decompressStream(c,&ob,&ib); }
static void f8(ZSTD_DCtx* c, const char* name){
  static const unsigned char big[]  = {0x28,0xB5,0x2F,0xFD,0x00,0x50,0x19,0x00,0x00,'a','b','c'};  /* window 1 MiB */
  static const unsigned char small[]= {0x28,0xB5,0x2F,0xFD,0x00,0x00,0x19,0x00,0x00,'a','b','c'};  /* window 1 KiB */
  size_t s0, s, r; int i, first=-1; size_t last=0;
  r=stream1(c,big,sizeof big); s0=ZSTD_sizeof_DCtx(c); printf("F8 %-10s after the big frame: %s, size %zu\n",name,en(r),s0);
  for(i=0;i<100;i++){ r=stream1(c,small,sizeof small); if(ZSTD_isError(r)) printf("  %s\n",en(r)); }
  printf("F8 %-10s after 100 small frames: size %zu\n",name,ZSTD_sizeof_DCtx(c));
  r=ZSTD_DCtx_reset(c,ZSTD_reset_session_and_parameters); printf("F8 %-10s after the reset: %s, size %zu\n",name,en(r),ZSTD_sizeof_DCtx(c));
  last=ZSTD_sizeof_DCtx(c);
  for(i=0;i<200;i++){ r=stream1(c,small,sizeof small); s=ZSTD_sizeof_DCtx(c); if(ZSTD_isError(r)) printf("  frame %d: %s\n",i,en(r)); if(s!=last){ printf("F8 %-10s size changes at frame %d after the reset: %zu to %zu\n",name,i,last,s); if(first<0)first=i; last=s; } }
  if(first<0) printf("F8 %-10s size never changes in 200 frames\n",name);
}
static void f2(void){   /* the hint while a header loads, both formats, each number of bytes held */
  static const unsigned char z[8] = {0x28,0xB5,0x2F,0xFD,0x00,0x00,0x19,0x00}, m[8] = {0x00,0x00,0x19,0x00,0x00,0x00,0x00,0x00}, s[8] = {0x50,0x2A,0x4D,0x18,0x10,0,0,0};
  const unsigned char* const f[3] = {z, s, m}; int k; size_t n;
  for (k = 0; k < 3; k++) for (n = 0; n < 8; n++) { unsigned char o[16]; ZSTD_DCtx* c=ZSTD_createDCtx(); ZSTD_outBuffer ob={o,sizeof o,0}; ZSTD_inBuffer ib={f[k],n,0}; size_t r;
    if (k == 2) ZSTD_DCtx_setParameter(c, ZSTD_d_format, ZSTD_f_zstd1_magicless);
    r = ZSTD_decompressStream(c,&ob,&ib); printf("F2 %s, %zu bytes held: hint %zd %s\n", k==0?"frame":k==1?"skippable":"magicless", n, ZSTD_isError(r)?-1:(ssize_t)r, en(r)); ZSTD_freeDCtx(c); }
}
int main(void){ f2(); f5(); f7();
  { ZSTD_DCtx* c=ZSTD_createDCtx(); f8(c,"heap"); ZSTD_freeDCtx(c); }
  { size_t n=8u<<20; void* w=malloc(n); ZSTD_DCtx* c=ZSTD_initStaticDCtx(w,n); f8(c,"static"); free(w); }
  return 0; }
