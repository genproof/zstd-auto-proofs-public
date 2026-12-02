#!/usr/bin/env python3
"""Seeds for the differential fuzzers: scripted scenarios over generated frames, and the upstream test frames."""
import os, random, struct, sys, glob
out = sys.argv[1]; golden = sys.argv[2:]
os.makedirs(out, exist_ok=True)
random.seed(1)
def inp(script, dicts, blobs, payload=b'', fl=0):
    h = struct.pack('<H', len(script)) + bytes([fl])
    for k in range(4): h += bytes((dicts[k] if k < len(dicts) else [0,0,0,0]))
    for k in range(4): h += bytes((blobs[k] if k < len(blobs) else [0,0,0,0]))
    assert len(h) == 35
    return h + bytes(script) + payload
ONESHOT, DEC, UDICT, UDDICT, SNEW, SSTEP, PARAM, RESET, DLOAD, DDMK, DDACC, COPY, NEWC, INFO, INIT, BLBEGIN, BLSTEP, BLOCK, INSERT, ADJ, OVER, SIZES, PART, SCHG, STABLE, SWHOLE = range(26)
n = 0
def w(b):
    global n
    open(os.path.join(out, 's%05d' % n), 'wb').write(b); n += 1
pl = bytes(random.randrange(256) for _ in range(600))
# level, windowlog/flags, sizes
for level in (0, 3, 8, 14, 24):
  for size in (2, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15):
    for p2 in (0x02, 0x03, 0x00, 0x13, 0x41, 0x63):
      blob = [2, level + 32 * (size % 3), p2, size]
      kinds = [
        [0, 0, 0, 0, 0],                                   # one-shot exact
        [0, 0, 6, 3, 0],                                   # large dst
        [0, 0, 2, 9, 0],                                   # small dst
        [25, 0, 0, 0, 200, 0],                             # chunks
        [4, 0, 5, 3, 0x10, 0xff, 0xff, 0x10, 0xff, 0xff, 0x10, 0xff, 0xff, 0x10, 0xff, 0xff],  # streaming steps
        [15, 0, 3, 0, 0, 16, 31, 0],                       # bufferless
        [13, 0, 1, 0, 0],                                  # info
      ]
      for script in kinds:
        w(inp([0] + script, [], [blob], pl))
# dictionaries
for dk in (1, 2, 3, 4, 5, 6):
  for size in (5, 7, 9, 11, 13):
    d = [[dk, 40, 2, 3], [2, 0, 0, 0], [3, 0, 0, 0]]
    blob = [3, 5, 0x03, size]
    w(inp([0, 2, 0, 0, 0, 0], d, [blob], pl))
    w(inp([0, 9, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0], d, [blob], pl))
    w(inp([0, 8, 0, 0, 0, 0, 0, 0], d, [blob], pl))
    w(inp([0, 19, 0, 0, 19, 0x80, 0, 19, 1, 0, 19, 2, 0, 19, 3, 0, 19, 4, 0, 19, 5, 0, 19, 6, 0], d, [blob], pl))
    w(inp([0, 15, 1, 0, 3, 0, 0, 16, 31, 0], d, [blob], pl))
    w(inp([0, 9, 0, 0, 14, 2, 0, 25, 0, 0, 200, 0], d, [blob], pl))
# blocks, in place, multi-frame, reset and reuse
for size in (5, 7, 9, 11):
  blob = [5, 3, 0, size]
  w(inp([0, 15, 0, 7, 0, 17, 0, 0, 0, 1, 0, 0, 1], [], [blob], pl))
  w(inp([0, 15, 0, 7, 0, 17, 0, 0, 0, 1, 6, 0, 1, 18, 9], [], [blob], pl))
  b2 = [2, 3, 0x03, size]
  for how in (0, 4, 8, 12, 1, 2, 3, 5, 6, 7):
    w(inp([0, 20, how, 0, 0], [], [b2], pl))
  w(inp([0, 25, 0, 0, 50, 0, 7, 0, 25, 0, 0, 200, 0, 7, 2, 7, 3, 25, 0, 0, 200, 0], [], [b2, b2], pl))
  w(inp([0, 25, 0, 2, 3, 200, 0, 25, 0, 0, 200, 0], [], [[2, 3, 0x63, size]], pl))
  w(inp([0, 24, 0, 0, 0, 5, 3, 0x10, 0xff, 0xff, 0x90, 0xff, 0xff, 0x90, 0xff, 0xff], [], [b2], pl))
  w(inp([0, 25, 0, 0, 1, 0, 0, 0, 0, 0, 0], [], [[4, 3, 0x03, size]], pl))
  w(inp([0, 25, 0, 0, 200, 0, 21], [], [[6, 3, 0x03, size]], pl, fl=0x60))
for f in golden:
  for name in glob.glob(f):
    b = open(name, 'rb').read()
    if len(b) > 300000: continue
    w(inp([0, 0, 0, 0, 0, 25, 0, 0, 200, 0, 15, 0, 3, 0, 0, 16, 31, 0], [], [[1, 0, 0, 0]], b))
print('seeds', n)

# the triggers that random scripts do not reach
# F6: declared 5 bytes, 2 raw bytes, then an empty last block; through the bufferless API and in chunks
f6 = bytes([0x28,0xB5,0x2F,0xFD, 0x20,0x05, 0x10,0,0, 0x61,0x62, 0x01,0,0])
for script in ([0, 15, 0, 3, 0, 0, 16, 31, 0], [0, 25, 0, 0, 2, 0], [0, 4, 0, 5, 8, 0x10, 3, 0x10, 3, 0x10, 3, 0x10, 3, 0x10, 3, 0x10, 3, 0x10, 3, 0x10, 3, 0x10, 3]):
    w(inp(script, [], [[1, 0, 0, 0]], f6))
# F4: ZSTD_d_refMultipleDDicts, two DDicts in the set, a frame of the second, decoded with the first
for fin in ([3, 0, 0, 0, 0], [0, 0, 0, 0, 0], [25, 0, 0, 0, 200, 0]):
    script = [0, 6, 68, 1, 0, 0, 0, 9, 0, 0, 9, 8, 1, 8, 5, 0, 8, 13, 0] + fin
    w(inp(script, [[2, 0, 0, 0], [3, 0, 0, 0]], [[11, 8, 0x0B, 7]], pl))
# exact bounds the fuzzer does not find by itself
def le32(v): return [v & 255, v >> 8 & 255, v >> 16 & 255, v >> 24 & 255]
for v in (131072, 131071, 131073, 1024, 1023):      # ZSTD_d_maxBlockSize at and around its bounds
  for size in (7, 11):
    w(inp([0, 6, 0x86] + le32(v) + [0, 0, 0, 0, 0], [], [[2, 3, 0x03, size]], pl))
for k in range(4):                                  # a dictionary cut at its tables' end, and one byte short
  for cut in (1, 3):
    d = [[7, 0, k, cut], [2, 0, 0, 0], [3, 0, 0, 0]]
    w(inp([0, 8, 0, 0, 0, 0, 0, 0], d, [[3, 5, 0x03, 7]], pl))
    w(inp([0, 9, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0], d, [[3, 5, 0x03, 7]], pl))
    w(inp([0, 2, 0, 0, 0, 0], d, [[3, 5, 0x03, 7]], pl))
print('seeds', n)
