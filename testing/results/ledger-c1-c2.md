| # | file:line (upstream) | function | verdict | why |
|---|---|---|---|---|
| 1 | `common/allocations.h:25` | `` | equivalent (argument + test) | an idiom edit: see its comment |
| 2 | `common/allocations.h:57` | `ZSTD_customFree` | equivalent (argument + test) | a field-by-field copy of every field |
| 3 | `common/bitstream.h:270` | `BIT_initDStream` | equivalent (argument + test) | the same cases |
| 4 | `common/bitstream.h:402` | `BIT_reloadDStreamFast` | equivalent (argument + test) | the same test on distances inside the objects |
| 5 | `common/bitstream.h:424` | `BIT_reloadDStream` | equivalent (argument + test) | the same test on distances inside the objects |
| 6 | `common/bitstream.h:435` | `BIT_reloadDStream` | equivalent (argument + test) | the same test on distances inside the objects |
| 7 | `common/entropy_common.c:121` | `FSE_readNCount_body` | equivalent (argument + test) | an idiom edit: see its comment |
| 8 | `common/entropy_common.c:170` | `FSE_readNCount_body` | equivalent (argument + test) | an idiom edit: see its comment |
| 9 | `common/fse.h:516` | `FSE_bitCost` | equivalent (argument + test) | a field-by-field copy of every field |
| 10 | `common/fse.h:528` | `FSE_peekSymbol` | equivalent (argument + test) | a field-by-field copy of every field |
| 11 | `common/fse.h:534` | `FSE_updateState` | equivalent (argument + test) | a field-by-field copy of every field |
| 12 | `common/fse.h:542` | `FSE_decodeSymbol` | equivalent (argument + test) | a field-by-field copy of every field |
| 13 | `common/fse.h:555` | `FSE_decodeSymbolFast` | equivalent (argument + test) | a field-by-field copy of every field |
| 14 | `common/mem.h:227` | `MEM_write64` | equivalent (argument + test) | an idiom edit: see its comment |
| 15 | `common/mem.h:228` | `MEM_write64` | equivalent (argument + test) | the same bytes on the verified little-endian target |
| 16 | `common/xxhash.h:3601` | `XXH64_update` | equivalent (argument + test) | the same test on distances inside the objects |
| 17 | `common/zstd_internal.h:220` | `ZSTD_wildcopy` | equivalent (argument + test) | a local only the asserts read: asserts.py keeps it for debug builds |
| 18 | `common/zstd_internal.h:225` | `ZSTD_wildcopy` | equivalent (argument + test) | an idiom edit: see its comment |
| 19 | `common/zstd_internal.h:231` | `ZSTD_wildcopy` | equivalent (argument + test) | an idiom edit: see its comment |
| 20 | `decompress/huf_decompress.c:146` | `HUF_getDTableDesc` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 21 | `decompress/huf_decompress.c:149` | `HUF_getDTableDesc` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 22 | `decompress/huf_decompress.c:197` | `HUF_DecompressFastArgs_init` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 23 | `decompress/huf_decompress.c:408` | `HUF_readDTableX1_wksp` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 24 | `decompress/huf_decompress.c:474` | `HUF_readDTableX1_wksp` | equivalent (argument + test) | an idiom edit: see its comment |
| 25 | `decompress/huf_decompress.c:483` | `HUF_readDTableX1_wksp` | equivalent (argument + test) | an idiom edit: see its comment |
| 26 | `decompress/huf_decompress.c:588` | `HUF_decompress1X1_usingDTable_internal_body` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 27 | `decompress/huf_decompress.c:642` | `HUF_decompress4X1_usingDTable_internal_body` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 28 | `decompress/huf_decompress.c:905` | `HUF_decompress4X1_usingDTable_internal` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 29 | `decompress/huf_decompress.c:909` | `HUF_decompress4X1_usingDTable_internal` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 30 | `decompress/huf_decompress.c:983` | `HUF_buildDEltX2` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 31 | `decompress/huf_decompress.c:985` | `HUF_buildDEltX2` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 32 | `decompress/huf_decompress.c:987` | `HUF_buildDEltX2` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 33 | `decompress/huf_decompress.c:1025` | `HUF_fillDTableX2ForWeight` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 34 | `decompress/huf_decompress.c:1031` | `HUF_fillDTableX2ForWeight` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 35 | `decompress/huf_decompress.c:1039` | `HUF_fillDTableX2ForWeight` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 36 | `decompress/huf_decompress.c:1047` | `HUF_fillDTableX2ForWeight` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 37 | `decompress/huf_decompress.c:1057` | `HUF_fillDTableX2ForWeight` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 38 | `decompress/huf_decompress.c:1060` | `HUF_fillDTableX2ForWeight` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 39 | `decompress/huf_decompress.c:1083` | `HUF_fillDTableX2Level2` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 40 | `decompress/huf_decompress.c:1090` | `HUF_fillDTableX2Level2` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 41 | `decompress/huf_decompress.c:1094` | `HUF_fillDTableX2Level2` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 42 | `decompress/huf_decompress.c:1101` | `HUF_fillDTableX2Level2` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 43 | `decompress/huf_decompress.c:1106` | `HUF_fillDTableX2Level2` | equivalent (argument + test) | the same cases |
| 44 | `decompress/huf_decompress.c:1187` | `HUF_readDTableX2_wksp` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 45 | `decompress/huf_decompress.c:1320` | `HUF_decodeStreamX2` | equivalent (argument + test) | the same test on distances inside the objects |
| 46 | `decompress/huf_decompress.c:1371` | `HUF_decompress1X2_usingDTable_internal_body` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 47 | `decompress/huf_decompress.c:1424` | `HUF_decompress4X2_usingDTable_internal_body` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 48 | `decompress/huf_decompress.c:1735` | `HUF_decompress4X2_usingDTable_internal` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 49 | `decompress/huf_decompress.c:1739` | `HUF_decompress4X2_usingDTable_internal` | equivalent (argument + test) | a struct by out-pointer or field: the same bytes |
| 50 | `decompress/huf_decompress.c:1889` | `HUF_decompress1X_usingDTable` | identical machine code |  |
| 51 | `decompress/huf_decompress.c:1920` | `HUF_decompress4X_usingDTable` | identical machine code |  |
| 52 | `decompress/zstd_ddict.c:66` | `ZSTD_copyDDictParameters` | identical machine code |  |
| 53 | `decompress/zstd_ddict.c:130` | `ZSTD_initDDict_internal` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 54 | `decompress/zstd_ddict.c:145` | `ZSTD_createDDict_advanced` | DIFFERENT (known: an extra global symbol) |  |
| 55 | `decompress/zstd_ddict.c:148` | `ZSTD_createDDict_advanced` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 56 | `decompress/zstd_ddict.c:150` | `ZSTD_createDDict_advanced` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 57 | `decompress/zstd_ddict.c:152` | `ZSTD_createDDict_advanced` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 58 | `decompress/zstd_ddict.c:154` | `ZSTD_createDDict_advanced` | equivalent (argument + test) | a field-by-field copy of every field |
| 59 | `decompress/zstd_ddict.c:173` | `ZSTD_createDDict` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 60 | `decompress/zstd_ddict.c:183` | `ZSTD_createDDict_byReference` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 61 | `decompress/zstd_ddict.c:215` | `ZSTD_freeDDict` | equivalent (argument + test) | a field-by-field copy of every field |
| 62 | `decompress/zstd_ddict.h:38` | `ZSTD_DDict_dictSize` | DIFFERENT (known: an extra global symbol) |  |
| 63 | `decompress/zstd_decompress.c:71` | `` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 64 | `decompress/zstd_decompress.c:131` | `ZSTD_DDictHashSet_expand` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 65 | `decompress/zstd_decompress.c:133` | `ZSTD_DDictHashSet_expand` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 66 | `decompress/zstd_decompress.c:148` | `ZSTD_DDictHashSet_expand` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 67 | `decompress/zstd_decompress.c:177` | `ZSTD_createDDictHashSet` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 68 | `decompress/zstd_decompress.c:182` | `ZSTD_createDDictHashSet` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 69 | `decompress/zstd_decompress.c:184` | `ZSTD_createDDictHashSet` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 70 | `decompress/zstd_decompress.c:195` | `ZSTD_freeDDictHashSet` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 71 | `decompress/zstd_decompress.c:198` | `ZSTD_freeDDictHashSet` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 72 | `decompress/zstd_decompress.c:201` | `ZSTD_freeDDictHashSet` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 73 | `decompress/zstd_decompress.c:208` | `ZSTD_DDictHashSet_addDDict` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 74 | `decompress/zstd_decompress.c:293` | `ZSTD_createDCtx_internal` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 75 | `decompress/zstd_decompress.c:296` | `ZSTD_createDCtx_internal` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 76 | `decompress/zstd_decompress.c:298` | `ZSTD_createDCtx_internal` | DIFFERENT (known: never-written bytes read as 0, default allocator) |  |
| 77 | `decompress/zstd_decompress.c:304` | `ZSTD_createDCtx_advanced` | DIFFERENT (known: an extra global symbol) |  |
| 78 | `decompress/zstd_decompress.c:312` | `ZSTD_createDCtx` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 79 | `decompress/zstd_decompress.c:327` | `ZSTD_freeDCtx` | equivalent (argument + test) | a field-by-field copy of every field |
| 80 | `decompress/zstd_decompress.c:329` | `ZSTD_freeDCtx` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 81 | `decompress/zstd_decompress.c:336` | `ZSTD_freeDCtx` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 82 | `decompress/zstd_decompress.c:339` | `ZSTD_freeDCtx` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 83 | `decompress/zstd_decompress.c:725` | `ZSTD_errorFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 84 | `decompress/zstd_decompress.c:727` | `ZSTD_errorFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 85 | `decompress/zstd_decompress.c:733` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 86 | `decompress/zstd_decompress.c:735` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 87 | `decompress/zstd_decompress.c:740` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 88 | `decompress/zstd_decompress.c:745` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 89 | `decompress/zstd_decompress.c:759` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 90 | `decompress/zstd_decompress.c:761` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 91 | `decompress/zstd_decompress.c:772` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 92 | `decompress/zstd_decompress.c:775` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 93 | `decompress/zstd_decompress.c:787` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 94 | `decompress/zstd_decompress.c:791` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | the same test on distances inside the objects |
| 95 | `decompress/zstd_decompress.c:796` | `ZSTD_findFrameSizeInfo` | equivalent (argument + test) | a struct return by out-pointer |
| 96 | `decompress/zstd_decompress.c:801` | `ZSTD_findFrameCompressedSize_advanced` | equivalent (argument + test) | a struct return by out-pointer |
| 97 | `decompress/zstd_decompress.c:824` | `ZSTD_decompressBound` | identical machine code |  |
| 98 | `decompress/zstd_decompress.c:844` | `ZSTD_decompressionMargin` | identical machine code |  |
| 99 | `decompress/zstd_decompress.c:947` | `ZSTD_DCtx_trace_end` | equivalent (argument + test) | same result: ranges that do not meet cannot pass the in-place test |
| 100 | `decompress/zstd_decompress.c:961` | `ZSTD_decompressFrame` | equivalent (argument + test) | same result: ranges that do not meet cannot pass the in-place test |
| 101 | `decompress/zstd_decompress.c:996` | `ZSTD_decompressFrame` | equivalent (argument + test) | same result: ranges that do not meet cannot pass the in-place test |
| 102 | `decompress/zstd_decompress.c:1017` | `ZSTD_decompressFrame` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 103 | `decompress/zstd_decompress.c:1021` | `ZSTD_decompressFrame` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 104 | `decompress/zstd_decompress.c:1024` | `ZSTD_decompressFrame` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 105 | `decompress/zstd_decompress.c:1045` | `ZSTD_decompressFrame` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 106 | `decompress/zstd_decompress.c:1059` | `ZSTD_decompressFrame` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 107 | `decompress/zstd_decompress.c:1064` | `ZSTD_decompressFrame` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 108 | `decompress/zstd_decompress.c:1167` | `ZSTD_decompressMultiFrame` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 109 | `decompress/zstd_decompress.c:1206` | `ZSTD_decompress` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 110 | `decompress/zstd_decompress.c:1437` | `ZSTD_refDictContent` | equivalent (argument + test) | 0 for equal pointers, upstream's expression otherwise |
| 111 | `decompress/zstd_decompress.c:1525` | `ZSTD_loadDEntropy` | equivalent (argument + test) | the same test on distances inside the objects |
| 112 | `decompress/zstd_decompress.c:1608` | `ZSTD_decompressBegin_usingDDict` | identical machine code |  |
| 113 | `decompress/zstd_decompress.c:1674` | `ZSTD_createDStream` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 114 | `decompress/zstd_decompress.c:1682` | `ZSTD_createDStream_advanced` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 115 | `decompress/zstd_decompress.c:1706` | `ZSTD_DCtx_loadDictionary_advanced` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 116 | `decompress/zstd_decompress.c:1788` | `ZSTD_DCtx_refDDict` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 117 | `decompress/zstd_decompress.c:1794` | `ZSTD_DCtx_refDDict` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 118 | `decompress/zstd_decompress.c:1799` | `ZSTD_DCtx_refDDict` | DIFFERENT (known: an extra global symbol) |  |
| 119 | `decompress/zstd_decompress.c:1805` | `ZSTD_DCtx_setMaxWindowSize` | identical machine code |  |
| 120 | `decompress/zstd_decompress.c:1820` | `ZSTD_dParam_getBounds` | DIFFERENT (known: an extra global symbol) |  |
| 121 | `decompress/zstd_decompress.c:1822` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 122 | `decompress/zstd_decompress.c:1825` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 123 | `decompress/zstd_decompress.c:1829` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 124 | `decompress/zstd_decompress.c:1832` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 125 | `decompress/zstd_decompress.c:1834` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 126 | `decompress/zstd_decompress.c:1838` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 127 | `decompress/zstd_decompress.c:1842` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 128 | `decompress/zstd_decompress.c:1846` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 129 | `decompress/zstd_decompress.c:1850` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 130 | `decompress/zstd_decompress.c:1854` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | the same cases |
| 131 | `decompress/zstd_decompress.c:1856` | `ZSTD_dParam_getBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 132 | `decompress/zstd_decompress.c:1865` | `ZSTD_dParam_withinBounds` | equivalent (argument + test) | a struct return by out-pointer |
| 133 | `decompress/zstd_decompress.c:1941` | `ZSTD_DCtx_setParameter` | identical machine code |  |
| 134 | `decompress/zstd_decompress.c:2033` | `ZSTD_DCtx_isOversizedTooLong` | equivalent (argument + test) | a field-by-field copy of every field |
| 135 | `decompress/zstd_decompress.c:2036` | `ZSTD_checkOutBuffer` | equivalent (argument + test) | an idiom edit: see its comment |
| 136 | `decompress/zstd_decompress.c:2046` | `ZSTD_checkOutBuffer` | equivalent (argument + test) | a struct parameter by pointer: the same comparison |
| 137 | `decompress/zstd_decompress.c:2123` | `ZSTD_decompressStream` | equivalent (argument + test) | a field-by-field copy of every field |
| 138 | `decompress/zstd_decompress.c:2164` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 139 | `decompress/zstd_decompress.c:2187` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 140 | `decompress/zstd_decompress.c:2191` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 141 | `decompress/zstd_decompress.c:2207` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 142 | `decompress/zstd_decompress.c:2259` | `ZSTD_decompressStream` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 143 | `decompress/zstd_decompress.c:2262` | `ZSTD_decompressStream` | equivalent (argument + test) | the allocator by pointer: the same calls in the same order |
| 144 | `decompress/zstd_decompress.c:2263` | `ZSTD_decompressStream` | DIFFERENT (known: never-written bytes read as 0, default allocator) |  |
| 145 | `decompress/zstd_decompress.c:2274` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 146 | `decompress/zstd_decompress.c:2281` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 147 | `decompress/zstd_decompress.c:2298` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 148 | `decompress/zstd_decompress.c:2300` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 149 | `decompress/zstd_decompress.c:2305` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 150 | `decompress/zstd_decompress.c:2323` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 151 | `decompress/zstd_decompress.c:2349` | `ZSTD_decompressStream` | equivalent (argument + test) | the same value: 0 for equal pointers, upstream's expression otherwise |
| 152 | `decompress/zstd_decompress.c:2353` | `ZSTD_decompressStream` | equivalent (argument + test) | a field-by-field copy of every field |
| 153 | `decompress/zstd_decompress_block.c:27` | `` | DIFFERENT (known: dst in the top MiB) |  |
| 154 | `decompress/zstd_decompress_block.c:711` | `ZSTD_decodeSeqHeaders` | equivalent (argument + test) | the same test on distances inside the objects |
| 155 | `decompress/zstd_decompress_block.c:729` | `ZSTD_decodeSeqHeaders` | equivalent (argument + test) | the same test on distances inside the objects |
| 156 | `decompress/zstd_decompress_block.c:786` | `ZSTD_decodeSeqHeaders` | equivalent (argument + test) | a field-by-field copy of every field |
| 157 | `decompress/zstd_decompress_block.c:815` | `ZSTD_overlapCopy8` | equivalent (argument + test) | one byte at a time, through memmove |
| 158 | `decompress/zstd_decompress_block.c:844` | `ZSTD_safecopy` | equivalent (argument + test) | an idiom edit: see its comment |
| 159 | `decompress/zstd_decompress_block.c:846` | `ZSTD_safecopy` | equivalent (argument + test) | the same test on distances inside the objects |
| 160 | `decompress/zstd_decompress_block.c:852` | `ZSTD_safecopy` | equivalent (argument + test) | one byte at a time, through memmove |
| 161 | `decompress/zstd_decompress_block.c:858` | `ZSTD_safecopy` | equivalent (argument + test) | the same test on distances inside the objects |
| 162 | `decompress/zstd_decompress_block.c:865` | `ZSTD_safecopy` | equivalent (argument + test) | the same test on distances inside the objects |
| 163 | `decompress/zstd_decompress_block.c:870` | `ZSTD_safecopy` | equivalent (argument + test) | the same test on distances inside the objects |
| 164 | `decompress/zstd_decompress_block.c:878` | `ZSTD_safecopy` | equivalent (argument + test) | one byte at a time, through memmove |
| 165 | `decompress/zstd_decompress_block.c:891` | `ZSTD_safecopyDstBeforeSrc` | equivalent (argument + test) | one byte at a time, through memmove |
| 166 | `decompress/zstd_decompress_block.c:895` | `ZSTD_safecopyDstBeforeSrc` | equivalent (argument + test) | the same test on distances inside the objects |
| 167 | `decompress/zstd_decompress_block.c:902` | `ZSTD_safecopyDstBeforeSrc` | equivalent (argument + test) | one byte at a time, through memmove |
| 168 | `decompress/zstd_decompress_block.c:916` | `ZSTD_execSequenceEnd` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 169 | `decompress/zstd_decompress_block.c:919` | `ZSTD_execSequenceEnd` | equivalent (argument + test) | a field-by-field copy of every field |
| 170 | `decompress/zstd_decompress_block.c:942` | `ZSTD_execSequenceEnd` | equivalent (argument + test) | the same test on distances inside the objects |
| 171 | `decompress/zstd_decompress_block.c:964` | `ZSTD_execSequenceEndSplitLitBuffer` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 172 | `decompress/zstd_decompress_block.c:967` | `ZSTD_execSequenceEndSplitLitBuffer` | equivalent (argument + test) | a field-by-field copy of every field |
| 173 | `decompress/zstd_decompress_block.c:991` | `ZSTD_execSequenceEndSplitLitBuffer` | equivalent (argument + test) | the same test on distances inside the objects |
| 174 | `decompress/zstd_decompress_block.c:1010` | `ZSTD_execSequence` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 175 | `decompress/zstd_decompress_block.c:1013` | `ZSTD_execSequence` | equivalent (argument + test) | a field-by-field copy of every field |
| 176 | `decompress/zstd_decompress_block.c:1034` | `ZSTD_execSequence` | equivalent (argument + test) | the same test on distances inside the objects |
| 177 | `decompress/zstd_decompress_block.c:1037` | `ZSTD_execSequence` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 178 | `decompress/zstd_decompress_block.c:1064` | `ZSTD_execSequence` | equivalent (argument + test) | the same test on distances inside the objects |
| 179 | `decompress/zstd_decompress_block.c:1109` | `ZSTD_execSequenceSplitLitBuffer` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 180 | `decompress/zstd_decompress_block.c:1112` | `ZSTD_execSequenceSplitLitBuffer` | equivalent (argument + test) | a field-by-field copy of every field |
| 181 | `decompress/zstd_decompress_block.c:1127` | `ZSTD_execSequenceSplitLitBuffer` | equivalent (argument + test) | the same test on distances inside the objects |
| 182 | `decompress/zstd_decompress_block.c:1130` | `ZSTD_execSequenceSplitLitBuffer` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 183 | `decompress/zstd_decompress_block.c:1157` | `ZSTD_execSequenceSplitLitBuffer` | equivalent (argument + test) | the same test on distances inside the objects |
| 184 | `decompress/zstd_decompress_block.c:1236` | `ZSTD_updateFseStateWithDInfo` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 185 | `decompress/zstd_decompress_block.c:1443` | `ZSTD_decodeSequence` | equivalent (argument + test) | an idiom edit: see its comment |
| 186 | `decompress/zstd_decompress_block.c:1598` | `ZSTD_decompressSequences_bodySplitLitBuffer` | equivalent (argument + test) | the same test on distances inside the objects |
| 187 | `decompress/zstd_decompress_block.c:1626` | `ZSTD_decompressSequences_bodySplitLitBuffer` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 188 | `decompress/zstd_decompress_block.c:1661` | `ZSTD_decompressSequences_bodySplitLitBuffer` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 189 | `decompress/zstd_decompress_block.c:1757` | `ZSTD_decompressSequences_body` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 190 | `decompress/zstd_decompress_block.c:1812` | `ZSTD_prefetchMatch` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 191 | `decompress/zstd_decompress_block.c:1814` | `ZSTD_prefetchMatch` | equivalent (argument + test) | a field-by-field copy of every field |
| 192 | `decompress/zstd_decompress_block.c:1818` | `ZSTD_prefetchMatch` | equivalent (argument + test) | an idiom edit: see its comment |
| 193 | `decompress/zstd_decompress_block.c:1820` | `ZSTD_prefetchMatch` | equivalent (argument + test) | the closing brace of the guard above it |
| 194 | `decompress/zstd_decompress_block.c:1870` | `ZSTD_decompressSequencesLong_body` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 195 | `decompress/zstd_decompress_block.c:1877` | `ZSTD_decompressSequencesLong_body` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 196 | `decompress/zstd_decompress_block.c:1879` | `ZSTD_decompressSequencesLong_body` | equivalent (argument + test) | the same test on distances inside the objects |
| 197 | `decompress/zstd_decompress_block.c:1892` | `ZSTD_decompressSequencesLong_body` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 198 | `decompress/zstd_decompress_block.c:1899` | `ZSTD_decompressSequencesLong_body` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 199 | `decompress/zstd_decompress_block.c:1907` | `ZSTD_decompressSequencesLong_body` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 200 | `decompress/zstd_decompress_block.c:1915` | `ZSTD_decompressSequencesLong_body` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 201 | `decompress/zstd_decompress_block.c:1926` | `ZSTD_decompressSequencesLong_body` | equivalent (argument + test) | the same test on distances inside the objects |
| 202 | `decompress/zstd_decompress_block.c:1938` | `ZSTD_decompressSequencesLong_body` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 203 | `decompress/zstd_decompress_block.c:1950` | `ZSTD_decompressSequencesLong_body` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 204 | `decompress/zstd_decompress_block.c:2115` | `ZSTD_totalHistorySize` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 205 | `decompress/zstd_decompress_block.c:2140` | `ZSTD_getOffsetInfo` | equivalent (argument + test) | an idiom edit: see its comment |
| 206 | `decompress/zstd_decompress_block.c:2200` | `ZSTD_decompressBlock_internal` | equivalent (argument + test) | an idiom edit: see its comment |
| 207 | `decompress/zstd_decompress_block.c:2233` | `ZSTD_decompressBlock_internal` | DIFFERENT (known: dst in the top MiB) |  |
| 208 | `decompress/zstd_decompress_block.c:2241` | `ZSTD_decompressBlock_internal` | equivalent (argument + test) | a struct by pointer or out-pointer: by-value semantics kept |
| 209 | `decompress/zstd_decompress_block.c:2283` | `ZSTD_checkContinuity` | equivalent (argument + test) | the comparison has no side effect |
| 210 | `decompress/zstd_decompress_block.c:2285` | `ZSTD_checkContinuity` | equivalent (argument + test) | 0 for equal pointers, upstream's expression otherwise |
| 211 | `decompress/zstd_decompress_byvalue.c:0` | `` | DIFFERENT (known: an extra global symbol) |  |
| 212 | `decompress/zstd_decompress_internal.h:211` | `` | equivalent (argument + test) | keeps upstream's size; the field is unused without ZSTD_TRACE |

Totals: DIFFERENT: 10, equivalent: 194, identical machine code: 8
