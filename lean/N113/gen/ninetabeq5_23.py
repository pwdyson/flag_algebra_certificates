#!/usr/bin/env python3
"""ninetabeq5_23.py CERT.txt WINDOWS.g6 NAME OUTDIR -- the tables of a two-orientation 9-vertex certificate of export9.py (bm9ju.py --comp: the same vectors for a graph and its complement) for NineScore.lean:
OUTDIR/<NAME>V<k>.lean (vectors), <NAME>L<k>.lean (labels), <NAME>Tab.lean (the two trees and `Good`). Exact check of all window totals first."""
import sys, itertools
import numpy as np
cert, win, name, out = sys.argv[1:5]; T = lambda i, j: i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
tok = open(cert).read().split(); N, O, r, nb = (int(tok[i]) for i in (1, 3, 5, 7)); at = 8; V = {}; assert O == 2 and r == 16 and N == 23
for b in range(nb): c = int(tok[at + 1]); V[c] = np.array(tok[at + 2:at + 2 + 2048 * r], np.int64).reshape(2048, r); at += 2 + 2048 * r
assert at == len(tok)
aut = {c: sum(all((c >> T(p[i], p[j]) & 1) == (c >> T(i, j) & 1) for i in range(5) for j in range(i)) for p in itertools.permutations(range(5))) for c in V}
sc = {c: any(all((c >> T(p[i], p[j]) & 1) != (c >> T(i, j) & 1) for i in range(5) for j in range(i)) for p in itertools.permutations(range(5))) for c in V}
F = {c: V[c] * (aut[c] * (1 + sc[c])) ** 0.5 for c in V}; top = max(np.abs(x).max() for x in F.values()); V = {c: np.rint(x * ((1 << 18) / top)).astype(np.int64) for c, x in F.items()}
tail = np.arange(2048); lab = np.zeros((1024, 2048), np.int64); vecs = {(0,) * r: 0}      # a root set counts once here, |Aut| times in check9.c (twice that if self-complementary)
ids = {c: np.array([vecs.setdefault(tuple(int(x) for x in row), len(vecs)) for row in V[c]]) for c in V}
for rc in range(1024):
    first = None
    for p, fx in itertools.product(itertools.permutations(range(5)), (0, 1)):
        c = sum(((rc ^ 1023 * fx) >> T(p[i], p[j]) & 1) << T(i, j) for i in range(5) for j in range(i))
        if c not in ids: continue
        u = tail ^ 2047 * fx; t = u & 1024
        for i in range(5): t = t | (u >> p[i] & 1) << i | (u >> 5 + p[i] & 1) << 5 + i
        row = ids[c][t]; first = row if first is None else first; assert (row == first).all()
    if first is not None: lab[rc] = first
def code(s): b = ''.join(format(ord(x) - 63, '06b') for x in s[1:]); return sum(int(b[k]) << k for k in range(36))
A = np.array([code(s.strip()) for s in open(win)]); tot = np.zeros(len(A), np.int64); X = np.array(list(vecs)); wt = (120, 8, 1); Ps = list(itertools.combinations(range(4), 2))
for R in itertools.combinations(range(9), 5):
    rest = [u for u in range(9) if u not in R]; rc = sum((A >> T(R[i], R[j]) & 1) << T(i, j) for i in range(5) for j in range(i)); x = []
    for P in Ps: a, b = rest[P[0]], rest[P[1]]; x.append(X[lab[rc, sum((A >> T(a, R[i]) & 1) << i | (A >> T(b, R[i]) & 1) << 5 + i for i in range(5)) | (A >> T(a, b) & 1) << 10]])
    for i, P in enumerate(Ps):
        for j, Q in enumerate(Ps): tot += wt[len(set(P) & set(Q))] * (x[i] * x[j]).sum(1)
print(f'{len(vecs)} vectors, {len(A)} windows, not negative {(tot >= 0).sum()}, largest total {tot.max():.4g}'); assert (tot < 0).all()
B = 1 << 64; pack = lambda v: sum(x * (B ** i + B ** (31 - i)) for i, x in enumerate(v)) % B ** 32
vl = [pack(v) for v in vecs]; vl += [0] * (-len(vl) % 16); lv = [sum(x << 2048 * i for i, x in enumerate(vl[k:k + 16])) for k in range(0, len(vl), 16)]
d = (len(lv) - 1).bit_length(); lv += [0] * ((1 << d) - len(lv)); ll = [sum(int(x) << 16 * i for i, x in enumerate(lab[rc])) for rc in range(1024)]
def sub(pre, idx, k, dep): return f'(.leaf {pre}{idx})' if k == dep else f'(.node {sub(pre, idx, k + 1, dep)} {sub(pre, idx + (1 << k), k + 1, dep)})'     # low bit first
def files(kind, xs, dep, top=3):        # one file per value of the low `top` bits
    for f in range(1 << top):
        w = open(f'{out}/{name}{kind}{f}.lean', 'w'); print(f'import N113.Score23\n\n/-! Written by `gen/ninetabeq5_23.py`; nothing here has to be trusted. -/\n\nnamespace N113.{name}\n\nopen N46 (Tree)\n', file=w)
        for i in range(f, len(xs), 1 << top): print(f'def {kind.lower()}{i} : Nat := 0x{xs[i]:x}', file=w)
        print(f'\ndef {kind}{f} : Tree := {sub(kind.lower(), f, top, dep)}', file=w)
        if kind == 'V': print('\nset_option maxRecDepth 100000\n\n/-- Every leaf holds sixteen vectors of the right form. -/\ntheorem ' + f'ok{f} : Nine23.okTree V{f} = true := by decide +kernel', file=w)
        print(f'\nend N113.{name}', file=w); w.close()
files('V', lv, d); files('L', ll, 10)
nest = lambda k, idx, c: f'{c}{idx}' if k == 3 else f'(.node {nest(k + 1, idx, c)} {nest(k + 1, idx + (1 << k), c)})'
inv = '\n'.join(f'theorem inv{b} : Nine.rowsOk labels {128 * b} 128 = true := by decide +kernel' for b in range(8))
open(f'{out}/{name}Tab.lean', 'w').write('\n'.join(f'import N113.{name}{c}{f}' for c in 'VL' for f in range(8)) + f'''

/-! The tables of the certificate `{name}` and their kernel checks; written by `gen/ninetabeq5_23.py`. -/

namespace N113.{name}

open N46 (Tree)

set_option maxRecDepth 100000

def vecs : Tree := {nest(0, 0, 'V')}
def labels : Tree := {nest(0, 0, 'L')}

{inv}

theorem good : Nine23.Good labels vecs where
  inv := fun r hr => by
    have h : r / 128 < 8 := by omega
    have h1 : 128 * (r / 128) ≤ r := by omega
    have h2 : r < 128 * (r / 128) + 128 := by omega
    generalize r / 128 = b at h h1 h2
    interval_cases b
''' + '\n'.join(f'    · exact Nine.rowsOk_spec inv{b} r h1 h2' for b in range(8)) + f'''
  ok := Nine23.okTree_spec (by simp only [vecs, Nine23.okTree, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, Bool.and_self])

end N113.{name}
''')
