# cap_host_test.py TMPDIR SCORE9 -- part of tests/test_caps.sh: score9's cap terms summed over the 9-subsets of
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# small hosts equal the direct formula, orderings included: sum over W of total(W) = sum over ordered R (8 vertices, S first), both orientations, of
# w[type(R, S)] * (sum over x outside R of B - |P n R| - (n - 8) 1{x in P}) = w (n - 8)(B - |P|). Type weights by a
# separate canonical form (networkx-free brute force on a hash of the cert's masks).
import sys, random, subprocess, itertools, os
T, SCORE9 = sys.argv[1], sys.argv[2]; random.seed(11); n = 11
def bp(i, j): return i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
def rnd_ok(A):      # ge7 test on every 7-, 8-, 9-subset (score9 refuses other windows)
    for s in (7, 8, 9):
        for c in itertools.combinations(range(n), s):
            m = sum(1 << v for v in c)
            if len({bin(A[v] & m).count('1') for v in c}) == 1: return False
    return True
while True:
    A = [0] * n
    for i in range(n):
        for j in range(i):
            if random.random() < .5: A[i] |= 1 << j; A[j] |= 1 << i
    if rnd_ok(A): break
CAPS = [(2 + 1, 7, 15), (4, 45, 8)]        # K3, C4: weights depend on a class invariant = degree sequence of R
full = (1 << n) - 1
def inv(m):        # an isomorphism invariant of R gives a well defined weight per type
    d = [0] * 8
    for i in range(1, 8):
        for j in range(i):
            if m >> bp(i, j) & 1: d[i] += 1; d[j] += 1
    return 1 + hash(tuple(sorted(d))) % 97
types = {}; direct = 0
def autclass(k, mask):
    out = []
    for p in itertools.permutations(range(k)):
        if all((mask >> bp(i, j) & 1) == (mask >> bp(p[i], p[j]) & 1) for i in range(1, k) for j in range(i)): out.append(p)
    return out
import math
def canon(AA, S, rest, auts):
    best = None
    for g in auts:
        so = [S[i] for i in g]
        for q in itertools.permutations(rest):
            v = so + list(q); m = 0
            for i in range(1, 8):
                for j in range(i):
                    if AA[v[i]] >> v[j] & 1: m |= 1 << bp(i, j)
            if best is None or m < best: best = m
    return best
memo = {}
for o in (0, 1):
    AA = A if o == 0 else [full & ~A[v] & ~(1 << v) for v in range(n)]
    for ci, (k, mask, B) in enumerate(CAPS):
        auts = autclass(k, mask)
        for c in itertools.combinations(range(n), k):
            S = next((list(p) for p in itertools.permutations(c) if all((AA[p[i]] >> p[j] & 1) == (mask >> bp(i, j) & 1)
                      for i in range(1, k) for j in range(i))), None)
            if S is None: continue
            P = sum(1 for x in range(n) if x not in c and not any(AA[x] >> s & 1 for s in S))
            for rest in itertools.combinations([v for v in range(n) if v not in c], 8 - k):
                v = S + list(rest); m = 0
                for i in range(1, 8):
                    for j in range(i):
                        if AA[v[i]] >> v[j] & 1: m |= 1 << bp(i, j)
                types.setdefault(ci, {})[m] = inv(m)
                direct += inv(m) * len(auts) * math.factorial(8 - k) * (n - 8) * (B - P)
# the cert lists one mask per class: classes by canon (slow) only among masks with equal invariant
with open(T + '/host.txt', 'w') as f:
    f.write(f'{n} 9 0\npool 2 135 ' + ' '.join(['0'] * 135) + '\npool 3 45 ' + ' '.join(['0'] * 45) + '\n')
    for ci, (k, mask, B) in enumerate(CAPS):
        auts = autclass(k, mask); seen = {}
        for m, w in types.get(ci, {}).items():
            AA = [sum(1 << j for j in range(8) if j != i and m >> bp(i, j) & 1) for i in range(8)]
            seen.setdefault(canon(AA, list(range(k)), list(range(k, 8)), auts), w)
        f.write(f'cap {k} {mask} {B} {len(seen)} ' + ' '.join(f'{m} {w}' for m, w in seen.items()) + '\n')
def g6(c):
    b = [A[c[j]] >> c[i] & 1 for j in range(1, 9) for i in range(j)]
    return 'H' + ''.join(chr(63 + int(''.join(map(str, b[i:i + 6])), 2)) for i in range(0, 36, 6))
W = '\n'.join(g6(c) for c in itertools.combinations(range(n), 9)) + '\n'
r = subprocess.run([SCORE9, T + '/host.txt'], input=W, capture_output=True, text=True, env=dict(os.environ, CG9_FAMILY='ge7'))
tot = sum(int(l.split()[1]) for l in r.stdout.splitlines()); k = len(r.stdout.splitlines())
print(f'host n = {n}: {k} windows, sum {tot}, direct {direct}')
sys.exit(0 if tot == direct and direct > 0 and k == math.comb(n, 9) else 1)
