#!/usr/bin/env python3
"""tables46.py VEC.json WINDOWS.g6 -- writes N46/Tables.lean to stdout: the data of the checker in Eval.lean.
labTab: 32768 bytes, code of a flag -> number of its label within its root type. vecs: root code (6 bits) -> table of packed vectors (48 digits
base 2^64, palindromes, modulo 2^3072). sched: per root set, six multipliers that pick the flag codes out of a spread window.
winTab: the 10,472 windows as 28-bit codes, bit i(i-1)/2 + j for i > j."""
import sys, json
from itertools import combinations, permutations
d = json.load(open(sys.argv[1])); idx, vec, block = d['idx'], d['vec'], d['block']; r = len(vec[0]); assert r == 24
bit = lambda i, j: i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
bl = sorted(set(block)); loc = {}; tabs = []
for b in bl:
    ls = [l for l in range(len(vec)) if block[l] == b]; assert len(ls) <= 256
    for i, l in enumerate(ls): loc[l] = i
    tabs.append(sum((sum(x << 64 * i for i, x in enumerate(vec[l] + vec[l][::-1])) % (1 << 3072)) << (3072 * i) for i, l in enumerate(ls)))
lab = sum(loc[idx[c]] << 8 * c for c in range(32768)); rootblk = [bl.index(block[idx[c]]) for c in range(64)]
W = set()
for s in open(sys.argv[2]):
    b = ''.join(format(ord(x) - 63, '06b') for x in s.strip()[1:]); a = 0; k = 0
    for j in range(1, 8):
        for i in range(j): a |= int(b[k]) << bit(i, j); k += 1
    def canon(a, seen={}): return a
    W.add(a); W.add((1 << 28) - 1 - a)
W = sorted(W)          # 10,480: the 8 self-complementary classes twice (harmless)
p = print
p('/-! Data for `N46/Eval.lean`, written by `gen/tables46.py`; nothing here has to be trusted. -/\n\nnamespace N46\n')
p('/-- A binary tree of numbers, read by the bits of an index, lowest first. -/\ninductive Tree where\n  | leaf : Nat → Tree\n  | node : Tree → Tree → Tree\n')
p(f'def labTab : Nat := {hex(lab)}\n')
for i, t in enumerate(tabs): p(f'def vec{i} : Nat := {hex(t)}')
def tree(c, k): return f'(.leaf vec{rootblk[c]})' if k == 6 else f'(.node {tree(c, k + 1)} {tree(c | 1 << k, k + 1)})'
p(f'\ndef vecs : Tree := {tree(0, 0)}\n')
rows = []
for R in combinations(range(8), 4):
    rest = [v for v in range(8) if v not in R]; g = []
    for x, y in combinations(rest, 2):
        s = R + (x, y); g.append(sum(1 << 15 * (27 - bit(s[i], s[j])) + bit(i, j) for i in range(1, 6) for j in range(i)))
    rows.append('⟨' + ', '.join(map(hex, g)) + '⟩')
p('structure Rec where\n  (g0 g1 g2 g3 g4 g5 : Nat)\n')
p('def sched : List Rec := [\n  ' + ',\n  '.join(rows) + ']\n')
p(f'def numWin : Nat := {len(W)}\n\ndef winTab : Nat := {hex(sum(w << 28 * i for i, w in enumerate(W)))}\n\nend N46')
