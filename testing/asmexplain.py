#!/usr/bin/env python3
"""asmexplain.py TREE_A TREE_B RESULT...: for each function whose machine code differs (asmcmp.sh's result.txt), the edits that
explain it: the function's own text differs between the trees, or it reaches through functions the compiler can inline one
whose text does.  What is left unexplained needs reading.  Comments and whitespace do not count as text."""
import os, re, sys
A, B = sys.argv[1], sys.argv[2]; RES = sys.argv[3:]
FILES = [os.path.join(d, f) for d in ('lib/common', 'lib/decompress') for f in sorted(os.listdir(os.path.join(B, d))) if f.endswith(('.c', '.h'))]
def strip(s):
    s = re.sub(r'/\*.*?\*/', ' ', s, flags=re.S); s = re.sub(r'//[^\n]*', ' ', s)
    return s
HEAD = re.compile(r'^([A-Za-z_][\w \t\*]*?(?:\n[ \t]*)?)\b([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*\{', re.M)
def funcs(root):
    out = {}
    for rel in FILES:
        p = os.path.join(root, rel)
        if not os.path.exists(p): continue
        s = strip(open(p, errors='replace').read())
        for m in HEAD.finditer(s):
            name = m.group(2)
            if name in ('if', 'for', 'while', 'switch', 'return', 'sizeof', 'defined'): continue
            i = m.end(); d = 1
            while i < len(s) and d:
                d += (s[i] == '{') - (s[i] == '}'); i += 1
            body = s[m.start():i]
            head = m.group(1)
            b = re.sub(r'\s+', ' ', body)   # a function defined twice under #if: both texts count
            out[name] = (out[name][0] + b if name in out else b, bool(re.search(r'static|INLINE', head, re.I)), rel)
    return out
FA, FB = funcs(A), funcs(B)
changed = {n for n in FB if n not in FA or FA[n][0] != FB[n][0]}
callees = {n: set(re.findall(r'\b([A-Za-z_]\w*)\s*\(', FB[n][0])) & set(FB) for n in FB}
def why(fn):
    base = re.sub(r'\.(part|constprop|isra|cold|lto_priv)\b.*', '', fn).replace('ZSTD_XXH64', 'XXH64')
    for suffix in ('', '_default', '_body', '_internal', '_body_default'):
        pass
    name = base
    if name not in FB:   # macro-generated: NAME_default and NAME_bmi2 wrap NAME_body
        for s in ('_default', '_bmi2'):
            if name.endswith(s):
                b = name[:-len(s)]
                name = b if b.endswith('_body') and b in FB else b + '_body' if b + '_body' in FB else b
                break
        if name not in FB and name + '_body' in FB: name += '_body'
    if name not in FB: return None, []
    seen, todo, hit = set(), [name], []
    while todo:
        f = todo.pop()
        if f in seen: continue
        seen.add(f)
        if f in changed: hit.append(f)
        for c in callees.get(f, ()):
            if c in FB and (FB[c][1] or FB[c][2] == FB[f][2]): todo.append(c)   # inlined: a static or inline callee, or one of the same file
    return name, sorted(hit)
for r in RES:
    rows = [l.split() for l in open(r) if l.strip()]
    ex = un = 0; lines = []
    for q in rows:
        if q[0] != 'DIFF': continue
        n, h = why(q[1])
        if h: ex += 1; lines.append('%-52s %s' % (q[1], ', '.join(h[:7]) + (' ...' if len(h) > 7 else '')))
        else: un += 1; lines.append('%-52s UNEXPLAINED (%s)' % (q[1], n))
    print('== %s: %d differ, %d explained, %d not' % (r, ex + un, ex, un))
    for l in sorted(lines): print(l)
