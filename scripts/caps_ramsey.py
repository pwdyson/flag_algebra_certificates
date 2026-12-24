#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
"""caps_ramsey.py CERT -- the value B of every "cap k mask B ..." line of an eq7 certificate, from known Ramsey numbers.

A cap line states: in every graph with no regular induced subgraph on exactly 7 vertices, at most B vertices are
adjacent to none of an induced copy of S (k vertices; i > j adjacent when bit i(i-1)/2 + j of mask is set). Let A be the
graph those vertices span. An independent set of A and one of S together are independent, so alpha(A) <= 6 - alpha(S);
A has no K7; and if S has an induced C4 then A has no triangle (K3 + C4 is 2-regular on 7 vertices). So
|A| <= R(w, 7 - alpha(S)) - 1, with w = 3 when S has an induced C4 and w = 7 otherwise.
Used: R(w,1) = 1, R(w,2) = w, R(3,3) = 6, R(3,4) = 9, R(3,5) = 14, R(3,6) = 18, R(3,7) = 23 (Radziszowski, Small Ramsey
numbers, Electron. J. Combin., Dynamic Survey 1). Exit 0 = every B is at least the bound.
"""
import sys
from itertools import combinations
R = {(3, 3): 6, (3, 4): 9, (3, 5): 14, (3, 6): 18, (3, 7): 23}
caps = sorted({tuple(map(int, l.split()[1:4])) for l in open(sys.argv[1]) if l.startswith('cap ')})
bad = 0
for k, m, B in caps:
    E = {(j, i) for i in range(k) for j in range(i) if m >> (i * (i - 1) // 2 + j) & 1}

    def deg(T):
        return [sum((min(x, y), max(x, y)) in E for y in T if y != x) for x in T]
    al = max(len(T) for r in range(1, k + 1) for T in combinations(range(k), r) if not any(deg(T)))
    c4 = any(deg(T) == [2] * 4 for T in combinations(range(k), 4))
    w = 3 if c4 else 7
    q = 7 - al
    b = 1 if q <= 1 else w if q == 2 else R.get((min(w, q), max(w, q)))
    ok = b is not None and B >= b - 1
    bad += not ok
    print(f'RESULT cap k {k} mask {m}: alpha {al}, induced C4 {"yes" if c4 else "no"}, '
          f'R({w},{q}) - 1 = {b and b - 1}, cap {B}: {"PASS" if ok else "FAIL"}')
print(f'CAPS OK: {len(caps)} cap values hold' if caps and not bad else 'CAPS FAIL')
sys.exit(bad > 0 or not caps)
