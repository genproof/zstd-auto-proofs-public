#!/usr/bin/env python3
"""Hand-made frames for the paths the fuzzers do not reach: sequences in RLE mode have only their extra bits in the
bitstream, so any literal length, match length and offset can be written directly."""
import os, struct, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
LLB = [0]*16+[1,1,1,1,2,2,3,3,4,6,7,8,9,10,11,12,13,14,15,16]
LLS = list(range(16))+[16,18,20,22,24,28,32,40,48,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000]
MLB = [0]*32+[1,1,1,1,2,2,3,3,4,4,5,7,8,9,10,11,12,13,14,15,16]
MLS = list(range(3,35))+[35,37,39,41,43,47,51,59,67,83,99,131,259,515,1027,2051,4099,8195,16387,32771,65539]
assert len(LLB)==len(LLS)==36 and len(MLB)==len(MLS)==53
def bits(seqs, llc, ofc, mlc):
    """seqs: (ll, ml, ofvalue).  The writer goes from the last sequence to the first: ll, ml, of extra bits."""
    acc = 0; n = 0
    def add(v, b):
        nonlocal acc, n
        assert 0 <= v < (1 << b) or b == 0
        acc |= v << n; n += b
    for ll, ml, ofv in reversed(seqs):
        add(ll - LLS[llc], LLB[llc]); add(ml - MLS[mlc], MLB[mlc]); add(ofv - (1 << ofc), ofc)
    add(1, 1)
    return acc.to_bytes((n + 7) // 8, 'little')
def block(lits, seqs, llc, ofc, mlc, last=1):
    L = len(lits)
    lit = bytes([0 | (3 << 2) | ((L & 15) << 4), (L >> 4) & 255, (L >> 12) & 255]) + lits   # raw, 20-bit size
    n = len(seqs)
    hdr = bytes([n]) if n < 128 else bytes([128 + (n >> 8), n & 255])
    body = lit + hdr + (bytes([0x54, llc, ofc, mlc]) + bits(seqs, llc, ofc, mlc) if n else b'')
    return struct.pack('<I', (len(body) << 3) | (2 << 1) | last)[:3] + body
def frame(blocks, wlog=17, fcs=None):
    wd = (wlog - 10) << 3
    if fcs is None: return b'\x28\xb5\x2f\xfd\x00' + bytes([wd]) + blocks
    return b'\x28\xb5\x2f\xfd\x80' + bytes([wd]) + struct.pack('<I', fcs) + blocks
def rle(n, last=0): return struct.pack('<I', (n << 3) | (1 << 1) | last)[:3] + b'x'
def inp(script, dicts, blobs, payload, fl=0):
    h = struct.pack('<H', len(script)) + bytes([fl])
    for k in range(4): h += bytes(dicts[k] if k < len(dicts) else [0,0,0,0])
    for k in range(4): h += bytes(blobs[k] if k < len(blobs) else [0,0,0,0])
    return h + bytes(script) + payload
lits = bytes((i * 7 + (i >> 8)) & 255 for i in range(70000))
of5 = 8   # code 3, value 8: offset 5
n = 0
def w(b):
    global n
    open(os.path.join(out, 'x%03d' % n), 'wb').write(b); n += 1
ONE = [0, 0, 0, 0, 0, 0]             # one-shot, the exact declared capacity
blob = [[1, 0, 0, 0]]
# split literals: the match runs into the literals still in dst -> ZSTD_execSequenceEndSplitLitBuffer
f = frame(block(lits, [(0, 126600, of5)], 0, 3, 52), fcs=131072)
w(inp(ONE, [], blob, f))
# the same from a dictionary: the match starts in it, and runs on into dst
dict_ = bytes(range(256)) * 40
for ofv in (2048, 4096 + 2000):
    c = ofv.bit_length() - 1
    f = frame(block(lits, [(0, 126600, ofv + 3)], 0, c, 52), fcs=131072)
    pl = f + dict_
    # the payload is one blob; the dictionary is a raw slice of the payload (mode 1): the frame's own bytes are fine as a dictionary
    w(inp([0, 2, 0, 0, 0, 0, 0], [[1, 80, 0, 0]], blob, f))
    w(inp([0, 9, 0, 0, 3, 0, 0, 0, 0], [[1, 80, 0, 0]], blob, f))
# the long decoder (a DDict is cold), split literals, the sequence that crosses the split
f = frame(block(lits, [(66000, 3, of5)], 35, 3, 0), fcs=131072)
w(inp([0, 9, 0, 0, 3, 0, 0, 0, 0], [[1, 80, 0, 0]], blob, f))
# ... and one that does not
f = frame(block(lits, [(100, 3, of5)], 25, 3, 0), fcs=131072)
w(inp([0, 9, 0, 0, 3, 0, 0, 0, 0], [[1, 80, 0, 0]], blob, f))
# more than 16 MiB of history, then more than 8 sequences -> ZSTD_getOffsetInfo
b = b''.join(rle(131072) for _ in range(130))
small = bytes(range(64))
f = frame(b + block(small, [(4, 5, of5)] * 9, 4, 3, 2), wlog=25)
w(inp([0, 0, 0, 0, 0, 4], [], blob, f))
# DDict set growth, and failure at each allocation
grow = [0, 6, 68, 1, 0, 0, 0, 9, 0, 0, 8, 5, 0, 10, 0, 0, 128]
w(inp(grow, [[2, 0, 0, 0]], [], b''))
w(inp(grow, [[2, 0, 0, 0]], [], b'', fl=0x60))
w(inp([2] + grow[1:], [[2, 0, 0, 0]], [], b'', fl=0x60))   # the same on a caller's allocator: ZSTD_customCallocP's failure
# the end of the fast path of ZSTD_execSequence, oend_w - op < sequenceLength, exactly: capacity = content + 32 is its edge, and
# the fast path's over-copy past the last match shows in dst, where ZSTD_execSequenceEnd's byte copy leaves nothing
for ml in (3, 5, 7, 8, 9, 12, 16, 17, 20):
    for off in (16, 17, 24, 40, 60):
        f = frame(block(lits[:64], [(64, ml, off + 3)], 25, (off + 3).bit_length() - 1, ml - 3), fcs=64 + ml)
        for d in (30, 31, 32, 33, 34, 35, 36):
            w(inp([0, 0, 0, 3, d, 0], [], blob, f))
# the same edge of ZSTD_execSequenceSplitLitBuffer, where oend_w is the literals' place.  70000 literals in a 128 KiB block lie
# at dst + 126576, so with 16 literals first the edge is at ml = 126544.  The second sequence fails, so dst shows what the first left.
for ml in range(126538, 126550):
    f = frame(block(lits, [(16, ml, 19), (16, 131074, 19)], 16, 4, 52), fcs=131072)
    w(inp(ONE, [], blob, f))
# src and dst overlapping (operation 20): dst inside src, so that ip passes op after a block, and src inside dst.  In both the limit
# of in-place decoding decides the result of an RLE block that needs more room than lies before ip
def raw(s, last=0): return struct.pack('<I', (s << 3) | last)[:3] + bytes((i * 7 + 3) & 255 for i in range(s))
for s in (0, 8, 16):
    for t in (16, 40):
        f = frame(raw(s) + rle(t, 1), fcs=s + t)
        for how in (6, 2):                         # one-shot, streamed; dst at b + x, src at b
            for x in range(1, 20):
                w(inp([0, 20, how, 3, 1, 0, 0, x, 0], [], blob, f))
for t in (16, 40):
    f = frame(rle(t, 1), fcs=t)
    for how in (5, 1):                             # one-shot, streamed; dst at b, src at b + x
        for d in (0, 1):
            for x in range(0, t + 2):
                w(inp([0, 20, how, 3, d, 0, 0, x, 0], [], blob, f))
# a skippable frame that claims 2^32 - 1 and 2^32 - 8 bytes of user data and is cut short: the frame-size functions and one-shot
for v in (0xFFFFFFFF, 0xFFFFFFF8):
    f = b'\x50\x2a\x4d\x18' + struct.pack('<I', v) + b'abcdefgh'
    w(inp(ONE, [], blob, f)); w(inp([0, 19, 0, 0, 0], [], blob, f))
# 70,000 literals split between dst and the context, under a Huffman table that does not decode
lh = struct.pack('<I', 2 | (3 << 2) | (70000 << 4) | (8 << 22)) + b'\x00' + b'\xff' * 8
f = frame(struct.pack('<I', (len(lh) << 3) | (2 << 1) | 1)[:3] + lh, fcs=100000)
w(inp(ONE, [], blob, f)); w(inp([0, 0, 0, 3, 40, 0], [], blob, f)); w(inp([2, 0, 0, 0, 0, 0], [], blob, f))
# split literals: a sequence that ends exactly at the end of the part in dst (70000 - 65536 = 4464 literals), then one with literals,
# or none, at the exact capacity and with room
for tail in ([(4200, 20, 19)], [(4200, 20, 19), (4300, 20, 19)], []):
    seqs = [(4464, 20, 19)] + tail
    c = 70000 + 20 * len(seqs)
    f = frame(block(lits, seqs, 31, 4, 17), fcs=c)
    for d in (0, 8, 40):
        w(inp([0, 0, 0, 3, d, 0], [], blob, f))
# more than 16 MiB of history, and a last block with under 4096 bytes of room
b = b''.join(rle(131072) for _ in range(130))
c = 130 * 131072 + 64 + 9 * 5 - 0
f = frame(b + block(small, [(4, 5, of5)] * 9, 4, 3, 2), wlog=25, fcs=c + 28)
for d in (0, 16, 200):
    w(inp([0, 0, 0, 3, d, 0], [], blob, f))
# long offsets after more than 16 MiB of history, under 4096 bytes of room: the choice of the sequence decoder, on a whole frame and
# on one whose bitstream is damaged
seqs = [(4, 5, (1 << 23) + 8)] * 9
f = frame(b + block(small, seqs, 4, 23, 2), wlog=25, fcs=130 * 131072 + 109)
for g in (f, f[:-1] + b'\x01', f[:-1] + bytes([f[-1] ^ 0x10]), f[:-3] + bytes([f[-3] ^ 0xff]) + f[-2:]):
    for d in (0, 16):
        w(inp([0, 0, 0, 0, 0, 8, 109 + d, 0], [], blob, g))
print('frames', n)
