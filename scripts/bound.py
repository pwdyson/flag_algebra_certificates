#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
"""bound.py CERT -- overflow bound for score9 and local_check on a certificate (exact Python integers).

score9 reads every certificate integer as a signed 64-bit integer and accumulates in signed 128-bit integers. This
script checks, from the certificate alone:
  (a) every integer in the file has |x| < 2^62;
  (b) a bound on the absolute value of any window total, and hence of every partial sum and product score9 forms:
      per ordering and orientation, a square term (w, r, k, q) contributes at most w * M^2 * C(N, k), with M = max|q|
      and N = n - r (the inner sum of formula (1) has at most sum_j C(k,j) C(N-k,k-j) = C(N,k) times M); a local
      term with t roots at most max|w_t| * sum_{k=0}^{8-t} C(n-t, k); a window total is a sum over 9! orderings and
      2 orientations, so
          B = 2 * 9! * ( sum over squares of w M^2 C(N,k)  +  sum over t of max|w_t| sum_k C(n-t, k) ),
      and B < 2^126 is required; a degree line "deg a b L" adds L ((a + b - 1)(n - 1) + (n - 1)(n - 2) + a b) inside
      the bracket (its term per ordered sample, see score9.c); a cap line "cap k mask B nt rmask w .." adds
      max(w) (B + n) (per ordered sample one type of the line can match, and |B - |P n R| - (n - 8) 1{x in P}| <= B + n);
  (c) for local_check: L = max|w_t| * sum_{i=0}^{6} C(16, i) (J has at most 16 vertices, types up to 6) < 2^126.
Prints the bounds as powers of two and exits 0 when all hold.
Usage: python3 -I bound.py cert.txt
"""
import sys
from math import comb, factorial, log2

cert = sys.argv[1]
LIM = 2 ** 62
n = None; sq = 0; pools = {}; nsq = 0; big = 0; poolc = 0; ncap = 0
with open(cert) as f:
    for line in f:
        a = line.split()
        if not a:
            continue
        v = [int(x) for x in a if x.lstrip('-').isdigit()]
        big = max(big, max((abs(x) for x in v), default=0))
        if n is None:
            n = int(a[0]); continue
        if a[0] == 'deg':
            # "deg a b L": per ordered sample and orientation |term| <= L ((a + b - 1)(n - 1) + (n - 1)(n - 2) + a b)
            da, db, dl = int(a[1]), int(a[2]), int(a[3])
            sq += dl * ((da + db - 1) * (n - 1) + (n - 1) * (n - 2) + da * db)
            continue
        if a[0] == 'cap':                    # "cap k mask B nt rmask_1 w_1 ..": weights at a[6], a[8], ..
            cb, ct = int(a[3]), int(a[4]); w = [int(x) for x in a[6::2]]
            if len(w) != ct or min(w, default=0) < 0:
                sys.exit(f'bad cap line: {ct} weights expected, all >= 0')
            sq += max(w, default=0) * (cb + n); ncap += 1
            continue
        if a[0] == 'pool':
            t = int(a[1]); w = [int(x) for x in a[3:]]
            pools[t] = max((abs(x) for x in w), default=0)
            continue
        if a[0] == 'poolc':                  # "poolc 2 135 ..": the complement-side pool, bounded as pool 2
            t = int(a[1]); poolc = max((abs(int(x)) for x in a[3:]), default=0)
            sq += poolc * sum(comb(n - t, k) for k in range(0, 8 - t + 1))
            continue
        r, k, w = int(a[0]), int(a[1]), int(a[4])
        q = [int(x) for x in a[6:]]
        M = max(abs(x) for x in q)
        sq += w * M * M * comb(n - r, k); nsq += 1
loc = sum(pools[t] * sum(comb(n - t, k) for k in range(0, 8 - t + 1)) for t in pools)
B = 2 * factorial(9) * (sq + loc)
L = max([poolc, *pools.values()]) * sum(comb(16, i) for i in range(0, 7))
ok = big < LIM and B < 2 ** 126 and L < 2 ** 126
print(f'host n = {n}; {nsq} squares' + (f', {ncap} cap lines' if ncap else '') + f'; largest |integer| in the file 2^{log2(big):.1f} (limit 2^62)')
print(f'window total bound B = 2^{log2(B):.1f} (limit 2^126); local sum bound L = 2^{log2(L) if L else 0:.1f} '
      f'(limit 2^126)')
print('OVERFLOW BOUND OK' if ok else 'OVERFLOW BOUND FAILS')
sys.exit(0 if ok else 1)
