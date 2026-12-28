#!/usr/bin/env python3
"""certmain.py STATE.npz BM8LS.py WINDOWS.g6 OUTDIR [K] -- the main certificate (kinds 6:1 and 4:2, symmetric vectors that depend on Phi, cap weights on Phi)
as OUTDIR/MainVec.lean for N113/MainEval.lean. STATE is of bm8ls.py --merge --capkey phi: every root set counted once.
Integers: vectors rounded to largest entry K (default 2^20); w_j C(N-8+j, j) = L for j <= 2; cap weight g = rint(2 q^2 scale^2 L / (N - 7)), 2 because the mirrored digits double every dot product.
Every window total (graph + complement, squares + caps) is checked here with exact integers, computed the way the Lean checker does."""
import sys, itertools, math
import numpy as np
state, src, wins, outd = sys.argv[1:5]; K = int(sys.argv[5]) if len(sys.argv) > 5 else 1 << 20; D = 72; TB = 70
z = np.load(state); N = int(z['host']); B = int(str(z['caps']).split(':')[1]); Y = z['Y']; qq = z['q'] ** 2; r = Y.shape[1]; H = 32; n = 2 * H; assert r <= H and B == 16     # a vector and its mirror image: n digits
c1, c2 = N - 7, math.comb(N - 6, 2); L = math.lcm(c1, c2); W = (L, L // c1, L // c2); print('host', N, 'cap', B, 'weights', W)
text = open(src).read(); head = text[text.index('T = lambda i, j'):text.index('def flags(G, k, l)')]
class A: kinds = '6:1,4:2'
a = A(); M = 8; log = lambda m: None; exec(head); assert Y.shape[0] == NF
sc = K / np.abs(Y).max(); Z = np.zeros((NF + 1, H), np.int64); Z[:NF, :r] = np.rint(Y * sc)      # row NF: the zero vector, for root types that are not kept
PC = [bin(x).count('1') for x in range(256)]
def rows(s):
    b = ''.join(format(ord(x) - 63, '06b') for x in s.strip()[1:]); q = [0] * 8; k = 0
    for j in range(1, 8):
        for i in range(j):
            if b[k] == '1': q[i] |= 1 << j; q[j] |= 1 << i
            k += 1
    return q
def phi(q, U, Mk):
    c = [(PC[q[v] & U] + 8 * PC[q[v] & Mk] + 64 * (Mk >> v & 1)) if U >> v & 1 else 0 for v in range(8)]
    return sum((128 * sum(c[u] ** 2 for u in range(8) if q[v] >> u & 1) + c[v]) ** 3 for v in range(8) if U >> v & 1)
canon6 = {}
def root(k, code):
    if (k, code) not in canon6:
        best = None
        for p in itertools.permutations(range(k)):
            c = sum((code >> T(p[i], p[j]) & 1) << T(i, j) for i in range(1, k) for j in range(i))
            if best is None or c < best[0]: best = (c, p)
        canon6[k, code] = (int(tables[k, 1 if k == 6 else 2][0][best[0]]), best[1])
    return canon6[k, code]
def vid(k, code, tails, tt):
    b, p = root(k, code)
    if b < 0: return NF
    d = 0
    for i, m in enumerate(tails): d |= sum((m >> p[j] & 1) << j for j in range(k)) << k * i
    return int(off[b] + tables[k, len(tails)][1][d | tt << k * len(tails)])
def six(q, R, x): return vid(6, sum((q[R[i]] >> R[j] & 1) << T(i, j) for i in range(1, 6) for j in range(i)), [sum((q[x] >> R[j] & 1) << j for j in range(6))], 0)
def code6(q, e): return sum((q[e[i]] >> e[j] & 1) << T(i, j) for i in range(1, 6) for j in range(i))
def four(c): return vid(4, c & 63, [c >> 6 & 15, c >> 10 & 15], c >> 14)
first = {}; same = [first.setdefault(Z[f].tobytes(), f) for f in range(NF + 1)]
f4 = [same[four(c)] for c in range(32768)]; ZERO = same[NF]
WIN = [rows(s) for s in open(wins)]; key = {}; used4 = set(); terms = []; capkeys = set(); mask = (1 << 64) - 1
for q0 in WIN:
    t6 = []; t4 = []; tc = []
    for q in (q0, [255 ^ 1 << v ^ q0[v] for v in range(8)]):
        for x in range(8):
            for y in range(x):
                R = [v for v in range(8) if v not in (x, y)]; ids = []
                for m, o in ((x, y), (y, x)):
                    p = phi(q, 255 ^ 1 << o, 1 << m); f = same[six(q, R, m)]
                    if p in key: assert key[p] == f, 'Phi does not separate two different vectors'
                    else: key[p] = f
                    ids.append(f)
                if ids != [ZERO, ZERO]: t6.append(ids)
        for R in itertools.combinations(range(8), 4):
            rest = [v for v in range(8) if v not in R]; t = [f4[code6(q, R + P)] for P in itertools.combinations(rest, 2)]; used4.update(t)
            if set(t) != {ZERO}: t4.append(t)
        for S in itertools.combinations(range(8), 3):
            if not (q[S[1]] >> S[0] & 1 and q[S[2]] >> S[0] & 1 and q[S[2]] >> S[1] & 1): continue
            sm = sum(1 << s for s in S); P = 255 & ~(q[S[0]] | q[S[1]] | q[S[2]] | sm)
            for v in range(8):
                if v in S: continue
                p = phi(q, 255 ^ 1 << v, sm); capkeys.add(p); tc.append((p, B - PC[P & ~(1 << v)] - (N - 7) * (P >> v & 1)))
    terms.append((t6, t4, tc))
ck = {k: i for i, k in enumerate(sorted({p & mask for p in capkeys}))}      # the search's key: Phi mod 2^64, sorted
assert len(ck) == len(capkeys) == len(qq), (len(ck), len(capkeys), len(qq))
g = {p: int(round(2 * float(qq[ck[p & mask]]) * sc * sc * L / (N - 7))) for p in capkeys}; GM = max(g.values())
dot = {}
def dt(u, v):
    if (u, v) not in dot: dot[u, v] = 2 * int(sum(int(i) * int(j) for i, j in zip(Z[u], Z[v])))
    return dot[u, v]
PR = list(itertools.combinations(range(4), 2)); ov = [[len(set(p) & set(s)) for s in PR] for p in PR]; tot = []
for t6, t4, tc in terms:
    s = sum(W[1] * (dt(u, u) + dt(v, v)) + 2 * W[0] * dt(u, v) for u, v in t6)
    tot.append(s + sum(W[ov[i][j]] * dt(t[i], t[j]) for t in t4 for i in range(6) for j in range(6)) + sum(g[p] * c for p, c in tc))
bound = 2 * ((28 * (2 * W[1] + 2 * W[0]) + 70 * (6 * W[2] + 24 * W[1] + 6 * W[0])) * n * K * K + 280 * GM * N)
print(f'{len(WIN)} windows, largest total {max(tot):.4g} ({"PASS" if max(tot) < 0 else "FAIL"}), smallest {min(tot):.4g}; {sum(t >= 0 for t in tot)} not negative; middle digit at most 2^{math.log2(bound):.2f}')
print(f'{len(key)} values of Phi 6:1, {len(used4)} flags 4:2, {len(g)} cap weights, largest 2^{math.log2(GM):.2f}, triangle terms per window {sum(len(t[2]) for t in terms) / len(terms):.1f}')
assert max(tot) < 0 and bound < (1 << TB) - 2
pk = lambda f: sum(int(x) << D * i for i, x in enumerate(list(Z[f]) + list(Z[f][::-1]))) % (1 << D * n)
def tree(ks, b, val, name):
    if not ks: return '(.leaf 0)'
    if len({val[k] for k in ks}) == 1: return f'(.leaf {name(val[ks[0]])})'
    return f'(.node {tree([k for k in ks if not k >> b & 1], b + 1, val, name)} {tree([k for k in ks if k >> b & 1], b + 1, val, name)})'
num = {f: i for i, f in enumerate(sorted(set(key.values()) - {ZERO}))}
bl = sorted({root(4, c)[0] for c in range(64)} - {-1}); lab = [0] * 32768; tabs = []
for b in bl:
    fs = sorted({f4[c] for c in range(32768) if root(4, c & 63)[0] == b and f4[c] in used4} - {ZERO}); loc = {f: i + 1 for i, f in enumerate(fs)}; assert len(fs) < 256
    for c in range(32768):
        if root(4, c & 63)[0] == b: lab[c] = loc.get(f4[c], 0)
    tabs.append(sum(pk(f) << D * n * i for f, i in loc.items()))
with open(f'{outd}/MainVec.lean', 'w') as fo:
    p = lambda *x: print(*x, file=fo)
    p(f'import N46.Tables\n\n/-! The main certificate for {N} vertices, written by `gen/certmain.py`; nothing here has to be trusted. -/\n\nnamespace N113.Main\n\nopen N46 (Tree)\n')
    p(f'/-! Weights for tails that share 0, 1, 2 vertices; the number of vertices; a bound for the cap weights. -/\n\ndef w0 : Nat := {W[0]}\ndef w1 : Nat := {W[1]}\ndef w2 : Nat := {W[2]}\ndef host : Nat := {N}\ndef gmax : Nat := {GM}\n')
    for f, i in num.items(): p(f'def v{i} : Nat := {hex(pk(f))}')
    p(f'\nset_option maxRecDepth 100000 in\ndef vec6 : Tree := {tree(sorted(key), 0, key, lambda f: "0" if f == ZERO else f"v{num[f]}")}\n')
    p(f'set_option maxRecDepth 100000 in\ndef capW : Tree := {tree(sorted(g), 0, g, str)}\n')
    p(f'def lab4 : Nat := {hex(sum(x << 8 * c for c, x in enumerate(lab)))}\n')
    for i, t in enumerate(tabs): p(f'def t{i} : Nat := {hex(t)}')
    def tr(c, k):
        if k == 6: b = root(4, c)[0]; return '(.leaf 0)' if b < 0 else f'(.leaf t{bl.index(b)})'
        return f'(.node {tr(c, k + 1)} {tr(c | 1 << k, k + 1)})'
    p(f'\ndef vec4 : Tree := {tr(0, 0)}\n\nend N113.Main')
