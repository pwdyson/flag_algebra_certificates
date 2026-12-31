#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026-2027 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
"""lit6.py mk TYPES HOST K C6 SIZE OUT            -- random PAIR6 file for score10 (tests)
lit6.py cmp WINDOWS PAIR6 LIST0 LIST1 -- LIST0 / LIST1: score10 --list lines without / with PAIR6: the differences against brute force (every one of the 1,440 maps of every 6-set of every 10-vertex graph, own column numbering)
lit6.py host                          -- the same brute-force function on random hosts of 11 and 12 vertices: the sum over all 10-sets = sum over the 6-sets W of (n - 8)(n - 9) |sum over the pairs outside W of c|^2 (over the maps)"""
import sys, itertools, random
from collections import defaultdict
PM = list(itertools.permutations(range(6))); IJ = [(i, j) for i in range(1, 6) for j in range(i)]; cache = {}
def maps(g):
    """g: dict-free 6x6 adjacency as tuple of rows (bit masks); smallest key and all (p, f) that reach it"""
    if g not in cache:
        best = None; hit = []
        for f in (0, 1):
            for p in PM:
                k = 0
                for i, j in IJ: k = 2 * k + ((g[p[i]] >> p[j] & 1) ^ f)
                if best is None or k < best: best = k; hit = []
                if k == best: hit.append((p, f))
        cache[g] = best, hit
    return cache[g]
dot = lambda a, b: sum(x * y for x, y in zip(a, b))
def rows_of(G, W, p, f, prs, col):
    pat = lambda u: sum(((G[u] >> W[p[i]] & 1) ^ f) << i for i in range(6))
    return {A: col(tuple(sorted((pat(A[0]), pat(A[1])))) + ((G[A[0]] >> A[1] & 1) ^ f,)) for A in prs}
def ten(G, V, n, col):
    """part of the 6-root squares in the total of the 10-set V (without the factor 56 C6)"""
    s = 0
    for W in itertools.combinations(V, 6):
        o = [v for v in V if v not in W]; prs = list(itertools.combinations(o, 2)); k, mp = maps(tuple(sum((G[w] >> x & 1) << j for j, x in enumerate(W)) for w in W)); t = 0
        for p, f in mp:
            r = rows_of(G, W, p, f, prs, lambda c: col(k, c))
            for A, B in itertools.combinations(prs, 2): t += (2 * (n - 8) if set(A) & set(B) else 2 * (n - 8) * (n - 9)) * dot(r[A], r[B])
            t += 2 * sum(dot(r[A], r[A]) for A in prs)
        assert 1440 % len(mp) == 0; s += 1440 // len(mp) * t
    return s
def dec(s):
    n = ord(s[0]) - 63; b = [(ord(c) - 63) >> (5 - i) & 1 for c in s[1:] for i in range(6)]; A = [0] * n; k = 0
    for j in range(n):
        for i in range(j):
            if b[k]: A[i] |= 1 << j; A[j] |= 1 << i
            k += 1
    return A
def main():
    r = random.Random(7); a = sys.argv
    if a[1] == 'mk':
        T = [list(map(int, l.split())) for l in open(a[2])]; K, S = int(a[4]), int(a[6]); f = open(a[7], 'w'); f.write(f'{a[3]} {K} {len(T)} {a[5]}\n')
        for k, m, _ in T: f.write(f'{k} {m}\n'); [f.write(' '.join(str(r.randint(-S, S)) for _ in range(K)) + '\n') for _ in range(m)]
        return 0
    if a[1] == 'host':
        bad = 0
        for n in (11, 12, 12):
            G = [0] * n; q = r.random() * .4 + .3
            for i in range(n):
                for j in range(i):
                    if r.random() < q: G[i] |= 1 << j; G[j] |= 1 << i
            D = {}; col = lambda k, c: D.setdefault((k, c), [r.randint(-9, 9) for _ in range(3)]); left = sum(ten(G, V, n, col) for V in itertools.combinations(range(n), 10)); right = 0
            for W in itertools.combinations(range(n), 6):
                k, mp = maps(tuple(sum((G[w] >> x & 1) << j for j, x in enumerate(W)) for w in W)); prs = list(itertools.combinations([v for v in range(n) if v not in W], 2))
                for p, f in mp: s = [sum(c) for c in zip(*rows_of(G, W, p, f, prs, lambda c: col(k, c)).values())]; right += 1440 // len(mp) * (n - 8) * (n - 9) * dot(s, s)
            print('host', n, left, right, 'ok' if left == right else 'BAD'); bad += left != right
        return bad > 0
    W = [dec(l.split()[0]) for l in open(a[2])]; f = open(a[3]); host, K, nT, C6 = map(int, f.readline().split()); F = {}
    def six(b): return any(len({bin(b[v] & sum(1 << u for u in V)).count('1') for v in V}) == 1 for V in itertools.combinations(range(8), 6))
    for _ in range(nT): k, m = map(int, f.readline().split()); F[k] = [None, [f.readline() for _ in range(m)]]
    def col(k, c):
        d, ls = F[k]
        if d is None:
            d = F[k][0] = {}; g = [0] * 6; bits = [k >> (14 - e) & 1 for e in range(15)]
            for (i, j), b in zip(IJ, bits):
                if b: g[i] |= 1 << j; g[j] |= 1 << i
            for x in range(64):
                for y in range(x, 64):
                    for z in (0, 1):
                        if not six([g[i] | (x >> i & 1) << 6 | (y >> i & 1) << 7 for i in range(6)] + [x | z << 7, y | z << 6]): d[x, y, z] = list(map(int, ls[len(d)].split()))
            assert len(d) == len(ls)
        return d[c]
    bad = num = 0
    for l0, l1 in zip(open(a[4]), open(a[5])):
        w, x, t0 = map(int, l0.split()); w1, x1, t1 = map(int, l1.split()); assert (w, x) == (w1, x1); A = W[w - 1]; G = [A[i] | (x >> i & 1) << 9 for i in range(9)] + [x]; s = 56 * C6 * ten(G, range(10), host, col); num += 1; bad += s != t1 - t0
        if s != t1 - t0: print('BAD', w, x, t1 - t0, s)
    print(f'{num} totals, {bad} different'); return bad > 0 or num == 0
sys.exit(main())
