#!/usr/bin/env python3
"""lists16.py OUTDIR NAME [TRIES] -- as lists45.py, for N_{>=6}(4,5) = 16 (allow: at least six vertices). NAME:
  a    all graphs on 1..10 vertices without a triangle, five independent vertices and a regular induced subgraph on six or more vertices, with the vertices as in glue45/graphs; none on 11.
  b4 b5 b6 b6w b7w b7    graphs without K4, 4K1 and a regular set of six or more that avoid an unavoidable set (HIT), one vertex at a time until none is left.
Writes G16<NAME>Cls, G16<NAME>Cov<k>, G16<NAME>Main. A class is up to isomorphism (no complements)."""
import sys, time, random, os
sys.argv = sys.argv[:3] + (sys.argv[3:] or ['4'])
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import combinations, permutations
from multiprocessing import Pool
from lists44 import TRI, pairs, rows_of, code_of, canon, tree
out, NAME, TRIES = sys.argv[1], sys.argv[2], int(sys.argv[3]); X = 'G16' + NAME; CHUNK = 40000
G = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../glue45/'); HIT = G + 'hit/'; DATA = G + 'graphs/'
def g6(s):
    n = ord(s[0]) - 63; b = [(ord(c) - 63) >> k & 1 for c in s[1:] for k in range(5, -1, -1)]; return n, sum(x << i for i, x in enumerate(b[:pairs(n)]))
SETS = {'a': (None, 11, 0), 'b4': ('ge4_4_5_4', 5, 4), 'b5': ('ge4_4_6_5', 6, 5), 'b6': ('ge4_4_7_6', 7, 6), 'b6w': ('ge4_4_8_6', 8, 6), 'b7w': ('ge4_4_9_7', 9, 7), 'b7': ('ge4_4_10_7', 10, 7)}
SET, TOP, K = SETS[NAME]
U = [g6(l.split()[0])[1] for l in open(HIT + SET + '.txt')] if SET else []
OK = (lambda m, d: (m, d) in ((3, 2), (5, 0)) or m >= 6) if NAME == 'a' else (lambda m, d: m == 4 and d in (0, 3) or m >= 6)
SIZES = (3, 5, 6, 7, 8, 9, 10, 11) if NAME == 'a' else (4, 6, 7, 8, 9, 10)
def autos(r):
    n = len(r); L = []
    def go(p):
        k = len(p)
        if k == n: L.append(tuple(p)); return
        for v in range(n):
            if v not in p and all((r[v] >> p[i] & 1) == (r[k] >> i & 1) for i in range(k)): go(p + [v])
    go([]); return L
TAB = {}                                                        # canonical code of u - x -> {neighbours of x in canonical places: (j, places: vertex of u -> canonical place, x -> -1)}
for j, c in enumerate(U):
    r = rows_of(c, K)
    for x in range(K):
        old = [v for v in range(K) if v != x]; h = [sum(1 << i for i, v in enumerate(old) if r[w] >> v & 1) for w in old]; code, o = canon(h)
        for al in autos(rows_of(code, K - 1)):                  # place i of the canonical graph -> al[i]
            pl = {old[o[i]]: al[i] for i in range(K - 1)}; m = sum(1 << pl[v] for v in old if r[x] >> v & 1); TAB.setdefault(code, {}).setdefault(m, (j, tuple(pl.get(v, -1) for v in range(K))))
def patterns(r):
    """{(neighbours, non-neighbours) of the new vertex: what it completes}: ('reg', size) or ('hit', j, the vertices of the entry, -1 = the new one)"""
    n = len(r); P = {}
    for m in SIZES:
        for S in combinations(range(n), m - 1):
            M = sum(1 << v for v in S); ds = [((r[v] & M).bit_count(), v) for v in S]; lo = min(ds)[0]; hi = max(ds)[0]
            if hi - lo > 1: continue
            for d in ((hi, hi + 1) if hi == lo else (hi,)):
                C = sum(1 << v for x, v in ds if x == d - 1)
                if C.bit_count() == d and OK(m, d): P[C, M & ~C] = ('reg', m)
    if U and n >= K - 1:
        for S in combinations(range(n), K - 1):
            code, o = canon([sum(1 << i for i, v in enumerate(S) if r[w] >> v & 1) for w in S])
            for m, (j, pl) in TAB.get(code, {}).items():
                C = sum(1 << S[o[i]] for i in range(K - 1) if m >> i & 1); M = sum(1 << v for v in S)
                P.setdefault((C, M & ~C), ('hit', j, tuple(S[o[p]] if p >= 0 else -1 for p in pl)))
    B = {}
    for (a, b), w in sorted(P.items(), key=lambda q: (q[0][0] | q[0][1]).bit_count()):
        if not any(c & ~a == 0 and d & ~b == 0 for c, d in B): B[a, b] = w
    return B
def prepare(key):
    c, n, fixed = key; r = rows_of(fixed if fixed is not None else c, n); P = patterns(r); Q = list(P); o = list(range(n))
    if fixed is None and n > 3:
        rnd = random.Random(c); best = None
        for t in range(TRIES):
            q = rnd.sample(range(n), n); x = tree(n, Q, q, 0)
            if best is None or x < best[0]: best = (x, q)
        o = best[1]
    pos = [0] * n; L = []
    for i, v in enumerate(o): pos[v] = i
    e = code_of(r, o); re = rows_of(e, n)
    for k, a, pat in tree(n, Q, o, 1):
        if pat:
            w = P[pat]
            q = [pos[v] for v in range(n) if (pat[0] | pat[1]) >> v & 1] + [k] if w[0] == 'reg' else [pos[v] if v >= 0 else k for v in w[2]]
            q += [v for v in range(k + 1) if v not in q]; assert max(q) == k; L.append((k, 65520 + w[1] if w[0] == 'reg' else 64000 + w[1], q))
        else:
            m = sum(1 << pos[v] for v in range(n) if a >> v & 1); L.append((k, None, canon([x | (m >> v & 1) << n for v, x in enumerate(re)] + [m])))
    kk, w = canon(re); assert kk == canon(r)[0]
    return e, w, L                                              # w: entry relabelled by w = the canonical code
def main():
    t0 = time.time(); ent = {}; hints = {}; lst = [0]; prev = None; tot = 0
    with Pool(int(os.environ.get('JOBS', 3))) as pool:
        for n in range(1, TOP):
            fx = {}
            if NAME == 'a':
                D = [g6(l.strip())[1] for l in open(f'{DATA}ge6_3_5_n{n}.g6')]; fx = {canon(rows_of(c, n))[0]: c for c in D}; assert len(fx) == len(D) and set(fx) == set(lst), n
                lst = [canon(rows_of(c, n))[0] for c in D]
            res = pool.map(prepare, [(c, n, fx.get(c)) for c in lst], 4); ent[n] = [x[0] for x in res]
            if prev: hints[n - 1] = finish(prev, lst, res, n)
            nxt = {}
            for x in res:
                for lf in x[2]:
                    if lf[1] is None: nxt.setdefault(lf[2][0], len(nxt))
            z = sum(len(x[2]) for x in res); tot += z; print(f'{NAME} order {n}: {len(res)} graphs, {z} leaves, {time.time() - t0:.0f} s; next order {len(nxt)}', flush=True); prev = res; lst = list(nxt)
        assert not lst; hints[TOP - 1] = finish(prev, [], [], TOP)
    print(f'{NAME}: {tot} leaves in all'); write(ent, hints)
def finish(prev, lst, res, n):
    idx = {c: i for i, c in enumerate(lst)}; H = []
    for x in prev:
        h = 0
        for s, (k, i, z) in enumerate(x[2]):
            if i is not None: q = z
            else:
                i = idx[z[0]]; w = res[i][1]; q = [0] * n
                for y in range(n): q[w[y]] = z[1][y]
            h |= (k | (i | sum(v << 4 * y for y, v in enumerate(q)) << 17) << 4) << 80 * s
        H.append((h, len(x[2])))
    return H
def write(ent, hints):
    w = lambda name, s: open(f'{out}/{name}.lean', 'w').write(s); head = f'\n/-! Written by `gen/lists16.py`. -/\n\nnamespace N113.{X}\n\n'; end = f'\nend N113.{X}\n'; opt = 'open Tree\n\nset_option maxRecDepth 100000\n\n'
    al = '(Nat.beq m 3 && Nat.beq d 2) || ((Nat.beq m 5 && Nat.beq d 0) || Nat.ble 6 m)' if NAME == 'a' else '(Nat.beq m 4 && (Nat.beq d 0 || Nat.beq d 3)) || Nat.ble 6 m'
    w(X + 'Cls', head[1:] + f'/-- Size and degree of a regular set that must not occur. -/\ndef allow (m d : Nat) : Bool := {al}\n\n/-- The unavoidable set: {len(U)} graphs on {K} vertices. -/\ndef U : Nat := {hex(sum(c << 72 * i for i, c in enumerate(U)))}\n'
      + ''.join(f'def cls{n} : Nat := {hex(sum(c << 72 * i for i, c in enumerate(ent[n])))}\n' for n in range(1, TOP)) + f'def cls{TOP} : Nat := 0\n' + end)
    files = []; cur = []; size = 0; P = f'allow U {len(U)} {K}'
    for n in range(1, TOP):
        a = 0
        while a < len(hints[n]):
            z = 1; leaves = hints[n][a][1]
            while a + z < len(hints[n]) and leaves + hints[n][a + z][1] <= 600 and z < 16: leaves += hints[n][a + z][1]; z += 1
            cur.append((n, a, [h for h, _ in hints[n][a:a + z]])); size += leaves; a += z
            if size >= CHUNK: files.append(cur); cur = []; size = 0
    if cur: files.append(cur)
    cnt = lambda n: len(ent[n]) if n < TOP else 0; done = {n: [] for n in range(1, TOP)}
    for k, F in enumerate(files):
        s = f'import N113.TreeHit\nimport N113.{X}Cls\n' + head + opt
        for n, a, hs in F:
            s += f'def h{n}_{a} : List Nat := [' + ',\n  '.join(map(hex, hs)) + f']\ntheorem cov{n}_{a} : okClassesU {P} cls{n} cls{n + 1} {cnt(n + 1)} {n} {a} h{n}_{a} = true := by decide +kernel\n'; done[n].append((a, len(hs)))
        w(f'{X}Cov{k:02d}', s + end)
    s = 'import N113.In17Check\n' + ''.join(f'import N113.{X}Cov{k:02d}\n' for k in range(len(files))) + head + 'open Tree\nopen In17 (below)\n\nset_option maxRecDepth 100000\n\n'
    for n in range(1, TOP):
        S = f'SettledU {P} cls{n} cls{n + 1} {cnt(n + 1)} {n} i'; s += f'theorem c{n}_0 : ∀ i < 0, {S} := fun i h => absurd h (Nat.not_lt_zero i)\n'
        for a, z in done[n]: s += f'theorem c{n}_{a + z} : ∀ i < {a + z}, {S} := below c{n}_{a} (okClassesU_spec cov{n}_{a})\n'
    s += '\nvariable {V : Type*}\n\ntheorem s1 (G : SimpleGraph V) : CovU ' + P + ' G 1 cls1 1 := CovU.one G (by decide +kernel)\n'
    s += ''.join(f'theorem s{n + 1} (G : SimpleGraph V) : CovU {P} G {n + 1} cls{n + 1} {cnt(n + 1)} := stepU (by norm_num) (s{n} G) c{n}_{cnt(n)}\n' for n in range(1, TOP))
    w(X + 'Main', s + end + f'\n#print axioms N113.{X}.s{TOP}\n'); print(f'{NAME}: {len(files)} coverage files, {sum(map(len, files))} theorems')
if __name__ == '__main__': main()
