/* fsewrap.c: FSE_readNCount on a run of zero counts long enough to wrap charnum: 341 MiB of repeat codes, then the count that ends
 * the table.  Upstream accepts it.  A bound on charnum in the repeat loop refuses it: that is the only input class where such a
 * bound changes a result.  Built on one lib/ tree; prints the result. */
#define FSE_STATIC_LINKING_ONLY
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "common/mem.h"
#include "common/fse.h"
#include "common/error_private.h"
static unsigned char* b; static unsigned long long pos;
static void put(unsigned v, int n){ int i; for(i=0;i<n;i++,pos++){ if(v>>i&1) b[pos>>3]|=1u<<(pos&7); else b[pos>>3]&=~(1u<<(pos&7)); } }
int main(void){ size_t cap=(size_t)360<<20; b=malloc(cap); memset(b,0xFF,cap);
 put(0,4); put(1,5);            /* table log 5; a first count of 0: the zero run follows */
 pos+=2ull*1431655765ull;       /* 3 * 1431655765 = 2^32 - 1 zeros in repeat codes of 3 */
 put(1,2);                      /* one more: charnum wraps */
 put(63,6);                     /* the count that ends the table */
 size_t n=(size_t)(pos/8)+16; memset(b+pos/8+1,0,15);
 { short c[256]; unsigned s=255,l=0; memset(c,0,sizeof c); size_t r=FSE_readNCount(c,&s,&l,b,n); printf("%zu bytes (%zu MiB): %s r=%zd maxSV=%u log=%u\n",n,n>>20,FSE_isError(r)?FSE_getErrorName(r):"ok",(ssize_t)r,s,l); } return 0; }
