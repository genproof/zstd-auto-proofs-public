#define ZSTD_STATIC_LINKING_ONLY
#include "zstd.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static char* rd(const char* n, size_t* l){FILE*f=fopen(n,"rb");fseek(f,0,2);*l=ftell(f);rewind(f);char*b=malloc(*l);fread(b,1,*l,f);fclose(f);return b;}
int main(int ac,char**av){ size_t n7,n8,n9,a,b,p1,p2; char*d7=rd("d7",&n7),*d8=rd("d8",&n8),*d9=rd("d9",&n9),*f7=rd("f7",&a),*q1=rd("p1",&p1),*q2=rd("p2",&p2);
 int mode=atoi(av[1]); char*fx=rd(mode?"f8n":"f9n",&b); char*src=malloc(a+b); memcpy(src,f7,a); memcpy(src+a,fx,b);
 size_t cap=p1+p2+1000; char*dst=malloc(cap); ZSTD_DCtx*c=ZSTD_createDCtx();
 ZSTD_DCtx_setParameter(c,ZSTD_d_refMultipleDDicts,ZSTD_rmd_refMultipleDDicts);
 ZSTD_DDict*D7=ZSTD_createDDict(d7,n7),*D8=ZSTD_createDDict(d8,n8);
 ZSTD_DCtx_refDDict(c,D7);
 if(mode) ZSTD_DCtx_refDDict(c,D8);          /* mode 1: the DDict referenced last stays valid */
 else ZSTD_DCtx_loadDictionary(c,d9,n9);     /* mode 0: the context's own DDict: the selection for frame 1 frees it */
 if(mode==2) ZSTD_DCtx_setParameter(c,ZSTD_d_refMultipleDDicts,ZSTD_rmd_refSingleDDict);   /* mode 2: the set is there, the parameter is off */
 size_t r=ZSTD_decompressDCtx(c,dst,cap,src,a+b);
 if(ZSTD_isError(r)) printf("mode %d: error %s\n",mode,ZSTD_getErrorName(r));
 else printf("mode %d: %zu bytes, frame 1 %s, frame 2 %s\n",mode,r,memcmp(dst,q1,p1)?"WRONG":"right",r==p1+p2&&!memcmp(dst+p1,q2,p2)?"right":"WRONG");
 return 0; }
