// A stream left inside a frame, one-shot decoding on its context into a buffer then freed, and the stream goes on: calls res_free makes
#include <stdlib.h>
#include "quickproof.h"
#include "zstd.h"
int main(void) {
	static const unsigned char first[] = { 0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x00, 0x19, 0x00, 0x00, 'a', 'b', 'c' };
	static const unsigned char second[] = { 0x28, 0xB5, 0x2F, 0xFD, 0x20, 0x03, 0x19, 0x00, 0x00, 'x', 'y', 'z' };
	ZSTD_DCtx *d = ZSTD_createDCtx();
	unsigned char *o = malloc(64), *dst2 = malloc(3);
	ZSTD_inBuffer in;
	ZSTD_outBuffer out;
	if (d == NULL || o == NULL || dst2 == NULL)
		return 0;
	in.src = first; in.size = 6; in.pos = 0;
	out.dst = o; out.size = 64; out.pos = 0;
	ZSTD_decompressStream(d, &out, &in);
	ZSTD_decompressDCtx(d, dst2, 3, second, sizeof second);
	free(dst2);
	in.size = sizeof first;
	ZSTD_decompressStream(d, &out, &in);
	ZSTD_freeDCtx(d);
	free(o);
	return 0;
}
