#!/usr/bin/env python3
"""Compare two GCC/clang assembly files (-S -ffunction-sections -fdata-sections) function by function.

A function's text is every line from its label to its `.size`, plus the jump tables and literals it
references.  Local labels (.L*) are renumbered in order of first use, and references to literal pools
(.LC*, .LCPI*) are replaced by the literal's contents, so two functions compare equal exactly when they
assemble to the same instructions with the same constants.

usage: asmcmp.py ORIG.s PATCHED.s  ->  one line per function: same | DIFF | only-orig | only-patched
"""
import re
import sys

LABEL = re.compile(r'^([A-Za-z_.$][\w.$]*):')
LOCAL = re.compile(r'\.L[\w.$]+|CSWTCH\.\d+')


def parse(path):
    lines = [l.rstrip('\n') for l in open(path)]
    # literal pools and jump tables: label -> its data lines (until the next label or section switch)
    data, cur = {}, None
    for l in lines:
        m = LABEL.match(l)
        s = l.strip()
        if m:
            cur = m.group(1) if m.group(1).startswith(('.L', 'CSWTCH')) else None
            if cur:
                data[cur] = []
            continue
        if s.startswith(('.section', '.text', '.globl', '.type', '.size', '.p2align', '.align')) and not s.startswith('.size\t.L'):
            cur = None
            continue
        if cur and s and not s.startswith('#'):
            data[cur].append(s)
    funcs, name, body = {}, None, []
    for l in lines:
        s = l.strip()
        m = LABEL.match(l)
        if name is None:
            if m and not m.group(1).startswith('.L'):
                name, body = m.group(1), []
            continue
        if s.startswith('.size') and s.split()[1].rstrip(',') == name:
            funcs[name] = body
            name = None
            continue
        if not s or s.startswith(('#', '.loc', '.file', '.cfi_', '.p2align', '.align', '.section', '.text')):
            continue
        body.append(s)
    return funcs, data


def norm(body, data):
    ren, out = {}, []

    def lit(lbl, depth=0):
        d = data.get(lbl)
        if d is None or depth > 2:
            return None
        return '[' + ';'.join(LOCAL.sub(lambda m: sub(m, depth + 1), x) for x in d) + ']'

    def sub(m, depth=0):
        lbl = m.group(0)
        if re.match(r'\.L(C|CPI)\d|CSWTCH', lbl) or (lbl in data and lbl not in labels_here):
            v = lit(lbl, depth)
            if v is not None:
                return 'LIT' + v
        if lbl not in ren:
            ren[lbl] = '.L_%d' % len(ren)
        return ren[lbl]

    labels_here = {LABEL.match(x).group(1) for x in body if LABEL.match(x)}
    for x in body:
        out.append(LOCAL.sub(sub, x))
    return out


def main():
    (fo, do), (fp, dp) = parse(sys.argv[1]), parse(sys.argv[2])
    for f in sorted(set(fo) | set(fp)):
        if f not in fp:
            print('only-orig', f)
        elif f not in fo:
            print('only-patched', f)
        else:
            print('same' if norm(fo[f], do) == norm(fp[f], dp) else 'DIFF', f)


main()
