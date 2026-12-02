/* genproof: the public functions with a struct parameter or return.  VST has no rule for those, so they stay out of the
 * clightgen unit (patch/decoder.c), and each is one forwarding call to the pointer form.  Nothing proved calls them. */
#define ZSTD_STATIC_LINKING_ONLY
#include "../zstd.h"

ZSTD_DCtx* ZSTD_createDCtx_advancedP(const ZSTD_customMem* customMem);
ZSTD_DDict* ZSTD_createDDict_advancedP(const void* dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod,
                                       ZSTD_dictContentType_e dictContentType, const ZSTD_customMem* customMem);
void ZSTD_dParam_getBoundsP(ZSTD_bounds* bounds, ZSTD_dParameter dParam);

ZSTD_DCtx* ZSTD_createDCtx_advanced(ZSTD_customMem customMem)
{
    return ZSTD_createDCtx_advancedP(&customMem);
}

ZSTD_DStream* ZSTD_createDStream_advanced(ZSTD_customMem customMem)
{
    return ZSTD_createDCtx_advancedP(&customMem);
}

ZSTD_DDict* ZSTD_createDDict_advanced(const void* dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod,
                                      ZSTD_dictContentType_e dictContentType, ZSTD_customMem customMem)
{
    return ZSTD_createDDict_advancedP(dict, dictSize, dictLoadMethod, dictContentType, &customMem);
}

ZSTD_bounds ZSTD_dParam_getBounds(ZSTD_dParameter dParam)
{
    ZSTD_bounds bounds;
    ZSTD_dParam_getBoundsP(&bounds, dParam);
    return bounds;
}
