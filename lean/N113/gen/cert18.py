#!/usr/bin/env python3
"""cert18.py STATE.npz BM8IS.py WINDOWS.g6 OUT.lean [K] -- the certificate of the cap (host 18, kinds 6:1 and 4:2, symmetric vectors) as tables for N113/CapEval.lean.
Integers: vectors rounded to largest entry K (default 2^20); weights w_j = 66, 6, 1 for tails that share j vertices (6006, 546, 91 divided by 91).
vec6: tree over the low bits of Phi (7 vertices, one marked) -> packed vector; lab4: code of 4 roots and 2 tail vertices -> label within its root type; vec4: root code -> table.
Every window total is checked here with exact integers, computed from these tables the way the Lean checker does."""
import sys, itertools, math
import numpy as np
state, src, wins, out = sys.argv[1:5]; K = int(sys.argv[5]) if len(sys.argv) > 5 else 1 << 20; D = 64; W = (66, 6, 1)
z = np.load(state); assert int(z['host']) == 18; Y = z['Y']; r = Y.shape[1]; n = 2 * r
text = open(src).read(); head = text[text.index('T = lambda i, j'):text.index('def flags(G, k, l)')]
class A: kinds = '6:1,4:2'; one = True
a = A(); M = 8; log = lambda m: None; exec(head)
assert Y.shape[0] == NF; Y = Y.copy()
for b, (k, l, code) in enumerate(blocks):      # the search counts a root set once per automorphism of its graph, the checker once
    E = [[0 if i == j else code >> T(i, j) & 1 for j in range(k)] for i in range(k)]
    Y[off[b]:off[b + 1]] *= math.sqrt(sum(all(E[p[i]][p[j]] == E[i][j] for i in range(k) for j in range(i)) for p in itertools.permutations(range(k))))
Z = np.rint(Y * (K / np.abs(Y).max())).astype(np.int64)
PC = [bin(x).count('1') for x in range(256)]
def rows(s):
    b = ''.join(format(ord(x) - 63, '06b') for x in s.strip()[1:]); q = [0] * 8; k = 0
    for j in range(1, 8):
        for i in range(j):
            if b[k] == '1': q[i] |= 1 << j; q[j] |= 1 << i
            k += 1
    return q
def phi(q, U, Mk):
    c = [(PC[q[v] & U] + 8 * PC[q[v] & Mk] + 64 * (Mk >> v & 1)) if U >> v & 1 else 0 for v in range(8)]
    return sum((128 * sum(c[u] ** 2 for u in range(8) if q[v] >> u & 1) + c[v]) ** 3 for v in range(8) if U >> v & 1)
canon6 = {}
def root(k, code):
    """(block, order) of a root code"""
    if (k, code) not in canon6:
        best = None
        for p in itertools.permutations(range(k)):
            c = sum((code >> T(p[i], p[j]) & 1) << T(i, j) for i in range(1, k) for j in range(i))
            if best is None or c < best[0]: best = (c, p)
        canon6[k, code] = (int(tables[k, 1 if k == 6 else 2][0][best[0]]), best[1])
    return canon6[k, code]
def vid(k, code, tails, tt):
    """flag number of roots with code, tails = masks over the roots, tt = pair inside the tail"""
    b, p = root(k, code); d = 0
    for i, m in enumerate(tails): d |= sum((m >> p[j] & 1) << j for j in range(k)) << k * i
    return int(off[b] + tables[k, len(tails)][1][d | tt << k * len(tails)])
def six(q, R, x): return vid(6, sum((q[R[i]] >> R[j] & 1) << T(i, j) for i in range(1, 6) for j in range(i)), [sum((q[x] >> R[j] & 1) << j for j in range(6))], 0)
def code6(q, e): return sum((q[e[i]] >> e[j] & 1) << T(i, j) for i in range(1, 6) for j in range(i))
def four(c): return vid(4, c & 63, [c >> 6 & 15, c >> 10 & 15], c >> 14)
first = {}; same = [first.setdefault(Z[f].tobytes(), f) for f in range(NF)]      # equal vectors: one number
f4 = [same[four(c)] for c in range(32768)]
WIN = [rows(s) for s in open(wins)]; key = {}; used4 = set(); terms = []
for q in WIN:
    t6 = []; t4 = []
    for x in range(8):
        for y in range(x):
            R = [v for v in range(8) if v not in (x, y)]; ids = []
            for m, o in ((x, y), (y, x)):
                p = phi(q, 255 ^ 1 << o, 1 << m); f = same[six(q, R, m)]
                if p in key: assert (Z[key[p]] == Z[f]).all(), 'Phi does not separate two different vectors'
                else: key[p] = f
                ids.append(key[p])
            t6.append(ids)
    for R in itertools.combinations(range(8), 4):
        rest = [v for v in range(8) if v not in R]; t4.append([f4[code6(q, R + P)] for P in itertools.combinations(rest, 2)]); used4.update(t4[-1])
    terms.append((t6, t4))
dot = {}
def dt(u, v):
    if (u, v) not in dot: dot[u, v] = int(sum(int(i) * int(j) for i, j in zip(Z[u], Z[v])))
    return dot[u, v]
PR = list(itertools.combinations(range(4), 2)); ov = [[len(set(p) & set(s)) for s in PR] for p in PR]; tot = []
for t6, t4 in terms:
    s = sum(W[1] * (dt(u, u) + dt(v, v)) + 2 * W[0] * dt(u, v) for u, v in t6)
    tot.append(s + sum(W[ov[i][j]] * dt(t[i], t[j]) for t in t4 for i in range(6) for j in range(6)))
bound = (28 * (2 * W[1] + 2 * W[0]) + 70 * (6 * W[2] + 24 * W[1] + 6 * W[0])) * n * K * K
print(f'{len(WIN)} windows, largest total {max(tot):.4g} ({"PASS" if max(tot) < 0 else "FAIL"}), smallest {min(tot):.4g}; middle digit at most 2^{math.log2(bound):.2f}; {len(key)} flags 6:1, {len(used4)} flags 4:2')
assert max(tot) < 0 and bound < 1 << D - 2
pk = lambda f: sum(int(x) << D * i for i, x in enumerate(list(Z[f]) + list(Z[f][::-1]))) % (1 << D * n)
def tree(ks, b):
    if not ks: return '(.leaf 0)'
    if len({key[k] for k in ks}) == 1: return f'(.leaf v{num[key[ks[0]]]})'
    return f'(.node {tree([k for k in ks if not k >> b & 1], b + 1)} {tree([k for k in ks if k >> b & 1], b + 1)})'
num = {f: i for i, f in enumerate(sorted(set(key.values())))}
bl = sorted({root(4, c)[0] for c in range(64)}); lab = [0] * 32768; tabs = []
for b in bl:
    fs = sorted({f4[c] for c in range(32768) if root(4, c & 63)[0] == b and f4[c] in used4}); loc = {f: i + 1 for i, f in enumerate(fs)}; assert len(fs) < 256      # label 0: the zero vector
    for c in range(32768):
        if root(4, c & 63)[0] == b: lab[c] = loc.get(f4[c], 0)
    tabs.append(sum(pk(f) << D * n * i for f, i in loc.items()))
with open(out, 'w') as g:
    p = lambda *x: print(*x, file=g)
    p('import N46.Tables\n\n/-! Vectors of the certificate for the common non-neighbours of a triangle, written by `gen/cert18.py`; nothing here has to be trusted. -/\n\nnamespace N113.Cap\n\nopen N46 (Tree)\n')
    for f, i in num.items(): p(f'def v{i} : Nat := {hex(pk(f))}')
    p(f'\nset_option maxRecDepth 100000 in\ndef vec6 : Tree := {tree(sorted(key), 0)}\n')
    p(f'def lab4 : Nat := {hex(sum(x << 8 * c for c, x in enumerate(lab)))}\n')
    for i, t in enumerate(tabs): p(f'def t{i} : Nat := {hex(t)}')
    def tr(c, k): return f'(.leaf t{bl.index(root(4, c)[0])})' if k == 6 else f'(.node {tr(c, k + 1)} {tr(c | 1 << k, k + 1)})'
    p(f'\ndef vec4 : Tree := {tr(0, 0)}\n\nend N113.Cap')
