#!/usr/bin/env python3
"""cert46.py FORMS.json WINDOWS.g6 OUT.json [--rank R] [--bound K] -- integer vectors for N46 from bm8.py's four-root forms.
Both orientations are folded in: the Gram matrix of a root type gets that of the complementary type, carried over by complementation,
so score(H) is already bm8's score(H) + score(complement). Each matrix is factored again (the R largest eigenvalues; one common scale, largest
entry K) and the result is checked in exact integers on every window and its complement: score as in Counting.lean, weights 780, 20, 1.
Codes: vertices 0..3 roots, 4, 5 tail; bit i(i-1)/2 + j for i > j. Labels: classes of codes under S4 x S2, by least code.
OUT: idx (32768 labels), vec (one row per label), block (root type of each label), max score."""
import sys, json, argparse
from itertools import permutations, combinations
import numpy as np
ap = argparse.ArgumentParser(); ap.add_argument('forms'); ap.add_argument('windows'); ap.add_argument('out')
ap.add_argument('--rank', type=int, default=32); ap.add_argument('--bound', type=int, default=1024); a = ap.parse_args()
bit = lambda i, j: i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
C = np.arange(32768); best = C.copy(); prs = [(i, j) for i in range(1, 6) for j in range(i)]
for p in permutations(range(4)):
    for q in ((4, 5), (5, 4)):
        s = p + q; c = np.zeros_like(C)
        for i, j in prs: c |= (C >> bit(s[i], s[j]) & 1) << bit(i, j)
        best = np.minimum(best, c)
reps = np.unique(best); idx = np.searchsorted(reps, best); NL = len(reps)
rootleast = {}
for c in range(64):                       # least code of a root graph
    rootleast[c] = min(sum((c >> bit(p[i], p[j]) & 1) << bit(i, j) for i in range(1, 4) for j in range(i)) for p in permutations(range(4)))
block = np.array([rootleast[int(r) & 63] for r in reps]); comp = idx[32767 - reps]
G = np.zeros((NL, NL)); rev = lambda c: int(format(c, '015b')[::-1], 2)
for b in json.load(open(a.forms)):
    assert b['root'] == 4
    l = idx[[rev(c) for c in b['flags']]]; F = np.array(b['forms'], float) / 1e6; g = F.T @ F
    assert len(set(l)) == len(l) and len(set(block[l])) == 1
    G[np.ix_(l, l)] += g; G[np.ix_(comp[l], comp[l])] += g
V = np.zeros((NL, a.rank)); lost = 0
for t in np.unique(block):
    l = np.where(block == t)[0]; ev, U = np.linalg.eigh(G[np.ix_(l, l)]); o = np.argsort(-ev)[:a.rank]
    lost = max(lost, 1 - ev[o].sum() / ev.sum()); V[np.ix_(l, range(len(o)))] = U[:, o] * np.sqrt(np.maximum(ev[o], 0))
Z = np.rint(V * (a.bound / np.abs(V).max())).astype(np.int64)
def windows():
    for s in open(a.windows):
        s = s.strip(); b = ''.join(format(ord(x) - 63, '06b') for x in s[1:]); m = np.zeros((8, 8), np.int64); k = 0
        for j in range(1, 8):
            for i in range(j): m[i, j] = m[j, i] = int(b[k]); k += 1
        yield m; yield 1 - m - np.eye(8, dtype=np.int64)
W = np.array(list(windows())); gram = Z @ Z.T; tot = np.zeros(len(W), np.int64)
for R in combinations(range(8), 4):
    P = list(combinations([v for v in range(8) if v not in R], 2)); lab = []
    for p in P:
        s = R + p; c = np.zeros(len(W), np.int64)
        for i, j in prs: c |= W[:, s[i], s[j]] << bit(i, j)
        lab.append(idx[c])
    for x in range(6):
        for y in range(6): tot += (780, 20, 1)[len(set(P[x]) & set(P[y]))] * gram[lab[x], lab[y]]
bnd = 70 * (6 * 1 + 24 * 20 + 6 * 780) * a.rank * int(np.abs(Z).max()) ** 2; assert bnd < 2 ** 62
print(f'{NL} labels, {len(np.unique(block))} root types, rank {a.rank}, largest entry {np.abs(Z).max()}, trace lost {lost:.3g}; {len(W)} windows, '
      f'max score {tot.max()}, min {tot.min()}, >= 0: {(tot >= 0).sum()}; |score| <= {bnd} = 2^{np.log2(float(bnd)):.1f}')
json.dump({'idx': idx.tolist(), 'vec': Z.tolist(), 'block': block.tolist(), 'max': int(tot.max())}, open(a.out, 'w'))
sys.exit(int(tot.max() >= 0))
