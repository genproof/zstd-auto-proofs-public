#!/usr/bin/env python3
"""docs/gen/regen_streammain.py ROOT > src/proof/dec/FS/StreamMainCode.v: regenerate src/proof/dec/FS/StreamMainCode.v (f_ZSTD_decompressStream cut in pieces) from src/zstd/code.v, with the
same definitions (ds_case_*, ds_switch_ls, ds_loop, ds_epilogue, ds_prologue) and ds_body_eq.  Usage: ROOT"""
import re, sys

root = sys.argv[1]
code = open(root + '/src/zstd/code.v').read()
start = code.index('Definition f_ZSTD_decompressStream := {|')
fb = code.index('fn_body :=', start) + len('fn_body :=')
end = code.index('|}.', fb)
body = code[fb:end].strip()


def group(s, i):
    """the balanced (...) starting at s[i] == '(' : returns end index (exclusive)"""
    assert s[i] == '(', s[i:i + 20]
    d = 0
    for j in range(i, len(s)):
        c = s[j]
        if c == '"':
            j2 = s.index('"', j + 1); continue
        if c == '(':
            d += 1
        elif c == ')':
            d -= 1
            if d == 0:
                return j + 1
    raise ValueError


def args(node):
    """('Ctor', [arg strings]) of a parenthesized node"""
    assert node[0] == '(' and node[-1] == ')'
    s = node[1:-1]
    m = re.match(r'\s*(\w+)', s)
    ctor, i, out = m.group(1), m.end(), []
    while i < len(s):
        if s[i].isspace():
            i += 1; continue
        if s[i] == '(':
            j = group(s, i); out.append(s[i:j]); i = j
        else:
            m = re.match(r'[^\s()]+', s[i:]); out.append(m.group(0)); i += m.end()
    return ctor, out


# the loop: (Swhile (Etempvar _someMoreWork tuint) ...); its parent: (Ssequence LOOP EPILOGUE)
li = body.index('(Swhile\n') if '(Swhile\n' in body else body.index('(Swhile')
lj = group(body, li)
loop = body[li:lj]
# the parent Ssequence: the innermost '(' before li that opens a group containing loop as its first argument
k = body.rfind('(Ssequence', 0, li)
pj = group(body, k)
ctor, a = args(body[k:pj])
assert ctor == 'Ssequence' and a[0] == loop, 'loop not first in its Ssequence'
epilogue = a[1]
prologue = body[:k] + 'REST' + body[pj:]
# the switch inside the loop
_, la = args(loop)
_, seq = args(la[1])
sw = seq[1]
swc, swa = args(sw)
assert swc == 'Sswitch'
ls = swa[1]
cases, labels = [], []
while ls != 'LSnil':
    c, x = args(ls)
    assert c == 'LScons'
    labels.append(x[0]); cases.append(x[1]); ls = x[2]
names = ['ds_case_init', 'ds_case_loadHeader', 'ds_case_read', 'ds_case_load', 'ds_case_flush', 'ds_case_default']
assert labels == ['(Some 0)', '(Some 1)', '(Some 2)', '(Some 3)', '(Some 4)', 'None'], labels
loop_new = loop.replace(swa[1], 'ds_switch_ls', 1)
assert loop_new.count('ds_switch_ls') == 1
lsdef = ''.join(f'(LScons {l} {n} ' for l, n in zip(labels, names)) + 'LSnil' + ')' * len(names)
out = ['(* GENERATED from src/zstd/code.v (f_ZSTD_decompressStream cut in pieces) by docs/gen/regen_streammain.py;',
       '   do not edit. *)',
       'From Coq Require Import String List ZArith.',
       'From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.',
       'Require Import Zstd.zstd.code.',
       'Import Clightdefs.ClightNotations.',
       'Local Open Scope Z_scope.', 'Local Open Scope string_scope.', 'Local Open Scope clight_scope.', '']
for n, c in zip(names, cases):
    out += [f'Definition {n} : statement :=', c + '.', '']
out += ['Definition ds_switch_ls : labeled_statements :=', '  ' + lsdef + '.', '',
        'Definition ds_loop : statement :=', loop_new + '.', '',
        'Definition ds_epilogue : statement :=', epilogue + '.', '',
        'Definition ds_prologue (REST: statement) : statement :=', prologue + '.', '',
        'Lemma ds_body_eq : fn_body f_ZSTD_decompressStream = ds_prologue (Ssequence ds_loop ds_epilogue).',
        'Proof.', '  reflexivity.', 'Qed.', '']
sys.stdout.write('\n'.join(out))
