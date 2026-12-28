#!/usr/bin/env python3
"""cov113.py main|cap WINDOWS.g6 OUTDIR -- tables of classes on 1..7 vertices, the window table and the hints of N113/CovEval.lean.
main: no regular induced subgraph on 7 or 8 vertices, classes up to complement; cap: also none that part of a disjoint triangle completes to 7 or more, no complements.
Writes OUTDIR/<Main|Cap>Tab.lean (tables, hints for n < 7) and OUTDIR/<Main|Cap>Hints<k>.lean (hints for n = 7, 8 files)."""
import sys, os
from itertools import combinations, permutations, product
from multiprocessing import Pool
kind, wins, out = sys.argv[1:4]; SYM = kind == 'main'; NAME = {'main': 'Main', 'cap': 'Cap'}[kind]; NB = 8
T = lambda i, j: i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
TR = [[T(i, j) if i != j else 0 for j in range(8)] for i in range(8)]
OK = lambda m, d: m >= 7 or (not SYM and (m >= 4 and d == 2 or m >= 6 and d <= 1))      # allowMain, allowCap
SUB = {n: [s for m in range(4 if not SYM else 7, n + 1) for s in combinations(range(n), m)] for n in range(9)}
def rows_of(c, n):
    r = [0] * n
    for i in range(1, n):
        for j in range(i):
            if c >> TR[i][j] & 1: r[i] |= 1 << j; r[j] |= 1 << i
    return r
def regular(r, n):
    for s in SUB[n]:
        M = sum(1 << v for v in s); d = {(r[v] & M).bit_count() for v in s}
        if len(d) == 1 and OK(len(s), min(d)): return s
def canon(c, n, r):
    col = [x.bit_count() for x in r]
    while True:
        new = [(col[v], tuple(sorted(col[u] for u in range(n) if r[v] >> u & 1))) for v in range(n)]
        rk = {k: i for i, k in enumerate(sorted(set(new)))}; new = [rk[k] for k in new]
        if len(set(new)) == len(set(col)): break
        col = new
    col = new; cells = [[v for v in range(n) if col[v] == k] for k in range(max(col) + 1)]; best = None
    for q in product(*[permutations(x) for x in cells]):
        o = [v for x in q for v in x]; d = 0
        for i in range(1, n):
            for j in range(i): d |= (r[o[i]] >> o[j] & 1) << TR[i][j]
        if best is None or d < best[0]: best = (d, o)
    return best
def cls(c, n):
    """(key, order, flip)"""
    k, o = canon(c, n, rows_of(c, n))
    if not SYM: return k, o, 0
    d = (1 << n * (n - 1) // 2) - 1 - c; k2, o2 = canon(d, n, rows_of(d, n)); return (k, o, 0) if k <= k2 else (k2, o2, 1)
def ext(x):
    a, n = x; R = []
    for m in range(1 << n):
        c = a | m << n * (n - 1) // 2; s = regular(rows_of(c, n + 1), n + 1)
        R.append((None, list(s) + [v for v in range(n + 1) if v not in s], len(s)) if s else cls(c, n + 1))
    return R
def main():
    win = []
    for s in open(wins):
        b = ''.join(format(ord(x) - 63, '06b') for x in s.strip()[1:]); a = k = 0
        for j in range(1, 8):
            for i in range(j): a |= int(b[k]) << TR[i][j]; k += 1
        win.append(a)
    key8 = {}
    with Pool(8) as P:
        for i, x in enumerate(P.starmap(cls, [(c, 8) for c in win], 64)): assert x[0] not in key8; key8[x[0]] = (i, x[1], x[2])
        tab = {1: [0]}; hints = {}; used = set()
        for n in range(1, 8):
            nxt = {}; hs = []
            for R in P.map(ext, [(a, n) for a in tab[n]], 4):
                H = 0
                for m, (k, o, f) in enumerate(R):
                    if k is None: idx = 32752 + f; f = 0
                    elif n < 7: idx = nxt.setdefault(k, len(nxt))
                    else:
                        idx, w, g = key8[k]; f ^= g; q = [0] * 8; used.add(idx)
                        for x in range(8): q[w[x]] = o[x]
                        o = q
                    H |= (idx | f << 15 | sum(v << 3 * x for x, v in enumerate(o)) << 16) << 40 * m
                hs.append(H)
            hints[n] = hs; tab[n + 1] = list(nxt) if n < 7 else win
    print(kind, 'classes', [len(tab[n]) for n in range(1, 9)], 'windows used', len(used), file=sys.stderr)
    with open(f'{out}/{NAME}Tab.lean', 'w') as f:
        p = lambda *a: print(*a, file=f)
        p(f'/-! Classes on 1..8 vertices for the {kind} list, written by `gen/cov113.py`; nothing here has to be trusted. -/\n\nnamespace N113.{NAME}\n')
        for n in range(1, 9): p(f'def cls{n} : Nat := ' + hex(sum(c << 28 * i for i, c in enumerate(tab[n]))))
        for n in range(1, 7): p(f'def hints{n} : List Nat := [' + ',\n  '.join(map(hex, hints[n])) + ']')
        p(f'\nend N113.{NAME}')
    B = -(-len(hints[7]) // NB)
    for k in range(NB):
        with open(f'{out}/{NAME}Hints{k}.lean', 'w') as f:
            print(f'/-! Extensions of the classes {k * B}.. on 7 vertices, written by `gen/cov113.py`; nothing here has to be trusted. -/\n\nnamespace N113.{NAME}\n\ndef hints7_{k} : List Nat := ['
                  + ',\n  '.join(map(hex, hints[7][k * B:(k + 1) * B])) + f']\n\nend N113.{NAME}', file=f)
        with open(f'{out}/{NAME}Cov{k}.lean', 'w') as f:
            print(f'import N113.CovEval\nimport N113.{NAME}Tab\nimport N113.{NAME}Hints{k}\n\n/-! Kernel checks written by `gen/cov113.py`: extensions of classes on 7 vertices. -/\n\nnamespace N113.{NAME}\n\nset_option maxRecDepth 100000\n', file=f)
            for s in range(k * B, min(len(hints[7]), (k + 1) * B), 2):
                print(f'theorem cov_{s} : okClasses allow{NAME} {str(SYM).lower()} cls7 cls8 {len(win)} 7 {s} ((hints7_{k}.drop {s - k * B}).take 2) = true := by decide +kernel', file=f)
            print(f'\nend N113.{NAME}', file=f)
main()
