#!/usr/bin/env python3
"""verify46.py VEC.json WINDOWS.g6 -- an independent exact check (plain Python integers, scores straight from the definition in Counting.lean, on the
windows and their complements) and of what the Lean side assumes: idx constant under S4 x S2, entries bounded. --mutant: one entry of a vector changed by a
quarter of the largest entry (some window must then be >= 0). --part I N: only every Nth window from the Ith."""
import sys, json
from itertools import combinations
av = [x for x in sys.argv[1:] if x != '--mutant']; I, N = (int(av[-2]), int(av[-1])) if '--part' in av else (0, 1)
d = json.load(open(av[0])); idx, vec = d['idx'], d['vec']; bit = lambda i, j: i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
K = max(abs(x) for v in vec for x in v)
if '--mutant' in sys.argv:
    l = max(range(len(vec)), key=lambda l: sum(x * x for x in vec[l])); vec[l][max(range(len(vec[l])), key=lambda i: abs(vec[l][i]))] //= 4
for a, b in ((1, 0), (2, 1), (3, 2), (5, 4)):          # generators of S4 x S2
    s = list(range(6)); s[a], s[b] = b, a
    for c in range(32768):
        e = sum((c >> bit(s[i], s[j]) & 1) << bit(i, j) for i in range(1, 6) for j in range(i))
        assert idx[e] == idx[c], (a, b, c)
worst = None; cnt = bad = 0; memo = {}
def dot(a, b):
    if (a, b) not in memo: memo[a, b] = memo[b, a] = sum(x * y for x, y in zip(vec[a], vec[b]))
    return memo[a, b]
for li, s in enumerate(open(av[1])):
    if li % N != I: continue
    b = ''.join(format(ord(x) - 63, '06b') for x in s.strip()[1:]); E = set(); k = 0
    for j in range(1, 8):
        for i in range(j):
            if b[k] == '1': E.add((i, j))
            k += 1
    for co in (0, 1):
        adj = lambda x, y: ((min(x, y), max(x, y)) in E) != bool(co); t = 0
        for R in combinations(range(8), 4):
            T = [p for p in combinations([v for v in range(8) if v not in R], 2)]
            L = [idx[sum(adj((R + p)[i], (R + p)[j]) << bit(i, j) for i in range(1, 6) for j in range(i))] for p in T]
            for x in range(6):
                for y in range(6): t += (780, 20, 1)[len(set(T[x]) & set(T[y]))] * dot(L[x], L[y])
        cnt += 1; bad += t >= 0; worst = t if worst is None else max(worst, t)
print(f'{cnt} windows, max score {worst}, >= 0: {bad}; largest entry {K}, {len(vec)} labels, vectors of length {len(vec[0])}'); sys.exit(bad > 0)
