#!/usr/bin/env python3
"""cov46.py OUTDIR -- the tables of classes on 1..7 vertices without a regular six and the hints of N46/Coverage.lean.
Writes OUTDIR/CovTables.lean and OUTDIR/Hints<k>.lean, and reads the 8-vertex windows from OUTDIR/Tables.lean (winTab).
For a class a on n vertices and a mask m < 2^n of neighbours of a new vertex n, the hint is idx + p << 16: p has 3-bit digits p_0, p_1, ..;
idx = 0: the vertices p_0..p_5 induce a regular graph; idx > 0: the graph relabelled by p is entry idx - 1 of the table for n + 1."""
import sys, re
from itertools import combinations, permutations, product
out = sys.argv[1]; NB = 16
T = lambda i, j: i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
TR = [[T(i, j) if i != j else 0 for j in range(8)] for i in range(8)]
SIX = {n: [s for s in combinations(range(n), 6)] for n in range(9)}
def rows_of(c, n):
    r = [0] * n
    for i in range(1, n):
        for j in range(i):
            if c >> TR[i][j] & 1: r[i] |= 1 << j; r[j] |= 1 << i
    return r
def six(r, n):
    for s in SIX[n]:
        M = sum(1 << v for v in s)
        if len({(r[v] & M).bit_count() for v in s}) == 1: return s
def canon(c, n, r):
    """(smallest code, order) over the orders compatible with a refined colouring of the vertices"""
    col = [x.bit_count() for x in r]
    while True:
        new = [(col[v], tuple(sorted(col[u] for u in range(n) if r[v] >> u & 1))) for v in range(n)]
        rk = {k: i for i, k in enumerate(sorted(set(new)))}; new = [rk[k] for k in new]
        if len(set(new)) == len(set(col)): break
        col = new
    col = new; cells = [[v for v in range(n) if col[v] == k] for k in range(max(col) + 1)]
    best = None
    for q in product(*[permutations(x) for x in cells]):
        o = [v for x in q for v in x]; d = 0
        for i in range(1, n):
            for j in range(i): d |= (r[o[i]] >> o[j] & 1) << TR[i][j]
        if best is None or d < best[0]: best = (d, o)
    return best
def main():
    text = open(out + '/Tables.lean').read()
    W = int(re.search(r'def winTab : Nat := (0x[0-9a-f]+)', text).group(1), 16); N8 = int(re.search(r'def numWin : Nat := (\d+)', text).group(1))
    win = [W >> 28 * i & (1 << 28) - 1 for i in range(N8)]
    key8 = {}
    for i, c in enumerate(win):
        k, o = canon(c, 8, rows_of(c, 8)); key8.setdefault(k, (i, o))
    tab = {1: [0]}; hints = {}
    for n in range(1, 8):
        nxt = {}; hs = []
        for a in tab[n]:
            H = 0
            for m in range(1 << n):
                c = a | m << n * (n - 1) // 2; r = rows_of(c, n + 1); s = six(r, n + 1)
                if s: o = list(s) + [v for v in range(n + 1) if v not in s]; idx = 0
                else:
                    k, o = canon(c, n + 1, r)
                    if n < 7: idx = nxt.setdefault(k, len(nxt)) + 1
                    else:
                        i, w = key8[k]; idx = i + 1        # win[i] relabelled by w = c relabelled by o
                        q = [0] * 8
                        for x in range(8): q[w[x]] = o[x]
                        o = q
                H |= (idx | sum(v << 3 * x for x, v in enumerate(o)) << 16) << 40 * m
            hs.append(H)
        hints[n] = hs; tab[n + 1] = list(nxt) if n < 7 else win
        print(n, len(tab[n]), '->', len(nxt) if n < 7 else 'windows', file=sys.stderr)
    reg = 0
    for c in range(1 << 15):
        if len({x.bit_count() for x in rows_of(c, 6)}) == 1: reg |= 1 << c
    with open(out + '/CovTables.lean', 'w') as f:
        p = lambda *a: print(*a, file=f)
        p('import N46.Tables\n\n/-! Classes on 1..7 vertices, written by `gen/cov46.py`; nothing here has to be trusted. -/\n\nnamespace N46\n')
        p('/-- Bit `c`: the graph on six vertices with code `c` is regular. -/\ndef regTab : Nat := ' + hex(reg))
        p('/-- 8-bit entries: `3 i` and `3 j` for the pair number `T(i, j)`; and `T(x, y)` at place `8 x + y`. -/')
        P = sorted((T(i, j), i, j) for i in range(1, 8) for j in range(i))
        p('def hi3 : Nat := ' + hex(sum(3 * i << 8 * k for k, i, j in P))); p('def lo3 : Nat := ' + hex(sum(3 * j << 8 * k for k, i, j in P)))
        p('def triTab : Nat := ' + hex(sum(TR[x][y] << 8 * (8 * x + y) for x in range(8) for y in range(8))))
        for n in range(1, 8): p(f'def cls{n} : Nat := ' + hex(sum(c << 28 * i for i, c in enumerate(tab[n]))))
        for n in range(1, 7): p(f'def hints{n} : List Nat := [' + ',\n  '.join(map(hex, hints[n])) + ']')
        p('\nend N46')
    B = -(-len(hints[7]) // NB)
    for k in range(NB):
        with open(f'{out}/Hints{k}.lean', 'w') as f:
            print(f'/-! Extensions of the classes {k * B}.. on 7 vertices, written by `gen/cov46.py`; nothing here has to be trusted. -/\n\nnamespace N46\n\ndef hints7_{k} : List Nat := ['
                  + ',\n  '.join(map(hex, hints[7][k * B:(k + 1) * B])) + ']\n\nend N46', file=f)
    print('block', B, [len(tab[n]) for n in range(1, 9)], file=sys.stderr)
main()
