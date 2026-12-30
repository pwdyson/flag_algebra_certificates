#!/usr/bin/env python3
"""cases16.py OUTDIR JOBS D [COUNT SEED] -- data for Lean (GlueTab16.lean) of the cases of ge6(4,5) at 16 with largest degree D: A = a graph of graphs/ge6_3_5_n<D>.g6 on D vertices, B = a graph of an unavoidable set (SETS) plus
free vertices, 16 vertices in all. COUNT: a random sample (default: every case). The clauses start with K4, independent fives and the regular sets of 6 and 7 vertices with at most 12 free pairs (gluecnf);
while CaDiCaL finds a graph, regular sets of six or more vertices of that graph are added. The refutation (LRAT) is trimmed and written to OUTDIR/D<D>_<a>_<b>.bin; one line per case on stdout.
Existing .bin files are kept. Environment: GLUECNF, CADICAL (the two programs). Stop: touch OUTDIR/STOP.
OUT (binary): numbers as length in bytes (4) + bytes, little endian: n, d, D (clauses, W bits each), k1..k6 (ends of the kinds below), e; then lists as count + numbers: es, ns, l6, l7, l4, l5, lbig, ld, ll.
BAD=hint|clause|edge|big (environment, tests): one hint, one literal, one known edge, one regular set made wrong."""
import sys, os, subprocess, time, random, glob
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); N = 16; K = N * (N - 1); W = K + 1
SETS = {**{D: 'ge4_4_10_7' for D in range(1, 6)}, 6: 'ge4_4_9_7', 7: 'ge4_4_8_6', 8: 'ge4_4_7_6', 9: 'ge4_4_6_5', 10: 'ge4_4_5_4'}
CAD = os.environ['CADICAL']; BAD = os.environ.get('BAD', '')
lines = lambda f: [l.split()[0] for l in open(f)]
A = lambda D: lines(f'{H}/graphs/ge6_3_5_n{D}.g6'); B = lambda D: lines(f'{H}/hit/{SETS[D]}.txt')
def regs(m):
    """labelled regular graphs on m vertices as bits in g6 order, increasing, degrees 1..m-2 and (m = 6) all; same order as GlueTab.lean"""
    P = [(a, b) for b in range(m) for a in range(b)]; at = [[k for k, p in enumerate(P) if v in p] for v in range(m)]; r = []
    def rec(v, x, d, deg):                                    # vertex by vertex from the last pair block down would not be sorted: sort at the end
        if v == m:
            if all(e == d for e in deg): r.append(x)
            return
        s = v * (v - 1) // 2
        for y in range(1 << v):
            e = deg[:]; e[v] = bin(y).count('1')
            for a in range(v): e[a] += y >> a & 1
            if max(e[:v + 1]) <= d and all(e[a] + m - 1 - v >= d for a in range(v + 1)): rec(v + 1, x | y << s, d, e)
    for d in range(m):
        if m * d % 2 == 0: rec(0, 0, d, [0] * m)
    return sorted(r)
R6 = regs(6); R7 = [x for x in regs(7) if 0 < bin(x).count('1') < 21]; assert len(R6) == 172 and len(R7) == 930
bitsnum = lambda s: sum(int(c) << i for i, c in enumerate(s))
IX = {**{(6, x): i for i, x in enumerate(R6)}, **{(7, x): 172 + i for i, x in enumerate(R7)}, (4, 63): 1102, (5, 0): 1103}
plit = lambda a, b, bit: b * (b - 1) + 2 * a + bit
POP = None
def regular_sets(adj):
    """all vertex sets of six or more vertices that induce a regular graph"""
    import numpy as np
    global POP
    if POP is None:
        s = np.arange(1 << N, dtype=np.uint32); c = np.zeros(1 << N, dtype=np.int8)
        for i in range(N): c += (s >> i & 1).astype(np.int8)
        POP = (s, c)
    s, c = POP; lo = np.full(1 << N, 99, np.int8); hi = np.full(1 << N, -1, np.int8)
    for v in range(N):
        d = c[s & adj[v]]; i = (s >> v & 1).astype(bool); lo = np.where(i, np.minimum(lo, d), lo); hi = np.where(i, np.maximum(hi, d), hi)
    return [int(x) for x in np.nonzero((lo == hi) & (c >= 6))[0]]
def num(x): b = x.to_bytes((x.bit_length() + 7) // 8, 'little'); return len(b).to_bytes(4, 'little') + b
def case(arg):
    out, D, a, b, ga, gb = arg; name = f'D{D}_{a}_{b}'; final = f'{out}/{name}.bin'
    if os.path.exists(out + '/STOP'): return f'{a} {b} STOPPED'
    if os.path.exists(final): return f'{a} {b} there'
    x = f'{out}/tmp/{name}'; free = 15 - D - (ord(gb[0]) - 63); t0 = time.time()
    r = subprocess.run([os.environ['GLUECNF'], '7', '12', '0', str(D), ga, f'{free}+{gb}', x + '.tag'], stdout=open(x + '.cnf', 'w')); assert r.returncode == 0
    var = {}; es = []; ns = []; tag = []
    for l in open(x + '.tag'):
        t = l.split()
        if t[0] == 'v': var[int(t[1])] = (int(t[2]), int(t[3]))
        elif t[0] in 'en': (es if t[0] == 'e' else ns).append((int(t[1]), int(t[2])))
        else: tag.append(l)
    inv = {p: k for k, p in var.items()}; first = len(tag); body = open(x + '.cnf').read().split('\n', 1)[1]; extra = ''; rounds = 0
    assert len(var) + len(es) + len(ns) == N * (N - 1) // 2 and body.count('\n') == first
    while True:
        open(x + '.cnf', 'w').write(f'p cnf {len(var)} {len(tag)}\n' + body + extra)
        r = subprocess.run([CAD, '--stabilize=0', '-t', '900', '-q', '--lrat', '--no-binary', x + '.cnf', x + '.lrat'], capture_output=True, text=True)
        if r.returncode == 20: break
        if r.returncode != 10: return f'{a} {b} TIMEOUT after {rounds} rounds'
        model = {int(y) for l in r.stdout.split('\n') if l[:1] == 'v' for y in l.split()[1:]}; adj = [0] * N
        for u, v in es + [var[k] for k in var if k in model]: adj[u] |= 1 << v; adj[v] |= 1 << u
        S = regular_sets(adj)
        if not S: return f'{a} {b} GRAPH WITHOUT REGULAR SETS {adj}'
        V = [[i for i in range(N) if s >> i & 1] for s in S]; fr = lambda v: sum((i, j) in inv for i in v for j in v if i < j)
        for v in sorted(V, key=lambda v: (fr(v), v))[:8]:      # the eight with the fewest free pairs
            bits = [(adj[v[i]] >> v[j]) & 1 for j in range(len(v)) for i in range(j)]
            c = [(-1 if z else 1) * inv[p] for p, z in zip(((v[i], v[j]) for j in range(len(v)) for i in range(j)), bits) if p in inv]
            assert c; extra += ' '.join(map(str, c)) + ' 0\n'; tag.append(f"s {len(v)} {' '.join(map(str, v))} {''.join(map(str, bits))}\n")
        rounds += 1
    msg = convert(x, final, D, var, es, ns, tag)
    for e in ('.cnf', '.tag', '.lrat'): os.remove(x + e)
    return f'{a} {b} UNSATISFIABLE {rounds} rounds, {len(tag) - first} sets added, {msg}, {time.time() - t0:.1f} s'
def convert(x, final, D, var, es, ns, tag):
    es, ns = es[:], ns[:]; sl = lambda y: plit(*var[abs(y)], int(y < 0)); lem = {}; order = []; no = len(tag)
    for l in open(x + '.lrat'):
        t = l.split()
        if t[1] == 'd': continue
        i = int(t[0]); r = [int(y) for y in t[1:]]; z = r.index(0); lem[i] = (r[:z], r[z + 1:-1]); order.append(i)
        if z == 0: last = i; break
    need = {last}; used = set()
    for i in reversed(order):
        if i in need:
            for h in lem[i][1]: (need if h in lem else used).add(h)
    L = [i for i in order if i in need]; X = {plit(a, b, 1) for a, b in es} | {plit(a, b, 0) for a, b in ns}
    def decode(l):
        t = l.split()
        if t[0] == 's':
            m = int(t[1]); v = [int(y) for y in t[2:2 + m]]; bits = t[2 + m]; P = [(a, b) for b in range(m) for a in range(b)]; S = sum(y << 5 * i for i, y in enumerate(v))
            c = [plit(v[a], v[b], int(s)) for (a, b), s in zip(P, bits)]; i = IX.get((m, bitsnum(bits)))
            if i is not None: return {6: 0, 7: 1, 4: 2, 5: 3}[m], i | S << 16, c
            assert m >= 6; return 4, m | S << 8 | sum(int(s) << (88 + 16 * b + a) for (a, b), s in zip(P, bits)), c
        v = int(t[1]); u = [int(y) for y in t[2:]]; assert len(u) == D + 1
        return 5, v | sum(y << (8 + 5 * i) for i, y in enumerate(u)), [plit(min(v, w), max(v, w), 1) for w in u]
    seg = [[] for _ in range(6)]
    for h in used: k, y, c = decode(tag[h - 1]); seg[k].append((y, h, frozenset(c)))
    cl = {}; ix = {}; codes = []; ends = []; k = 0
    for s in seg:
        s.sort(key=lambda t: t[:2]); lst = []; prev = None
        for y, h, c in s:
            if y != prev: lst.append(y); k += 1; prev = y      # the same set can appear more than once
            ix[h] = k - 1; cl[h] = c
        codes.append(lst); ends.append(k)
    for i in L: ix[i] = k; cl[i] = frozenset(sl(y) for y in lem[i][0]); k += 1
    neg = lambda l: l ^ 1; mask = lambda c: sum(1 << l for l in c); slots = {ix[h]: mask(c) for h, c in cl.items()}
    if BAD == 'clause': j = ix[seg[0][0][1]]; slots[j] &= slots[j] - 1
    if BAD == 'big': codes[4][0] ^= 1 << (88 + 16)            # turns one pair of the first large pattern: no longer regular
    q = 18 if k < 1 << 17 else 20                           # width of a clause number, as in GlueTab16.lean
    DD = int(''.join(format(slots[j], f'0{W}b') for j in reversed(range(k))), 2); rows = []; nh = 0
    for w, i in enumerate(L):
        F = set(cl[i]) | X; h = 0; m = 0
        for c in lem[i][1]:
            r = [y for y in cl[c] if y not in F]
            if len(r) > 1: raise SystemExit(f'hint not unit in {i}')
            if r and neg(r[0]) in F: continue
            j = ix[c]
            if BAD == 'hint' and w == len(L) - 2 and m == 0: j = (j + 1) % 5
            h |= j << (q * m); m += 1
            if not r: break
            F.add(neg(r[0]))
        else: raise SystemExit(f'no conflict in {i}')
        if m > 128: return f'{m} HINTS in a lemma'
        rows.append(m | (m - 1).bit_length() << 8 | mask(F) << 16 | h << (16 + W)); nh += m
    if k >= 1 << 19: return f"{k} CLAUSES, too many for 20 bits"
    if BAD == 'edge': ns.append(es.pop(0))
    pr = lambda l: [32 * b + a for a, b in l]
    with open(final + '.part', 'wb') as f:
        for y in (N, D + 1, DD, *ends, k): f.write(num(y))
        for l in (pr(es), pr(ns), *codes, rows): f.write(num(len(l)) + b''.join(map(num, l)))
    os.rename(final + '.part', final)
    return f'{len(order)} lemmas, {len(L)} kept, {nh} hints, original clauses {[len(c) for c in codes]}, {os.path.getsize(final) / 1e6:.2f} MB'
if __name__ == '__main__':
    out, jobs, D = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); os.makedirs(out + '/tmp', exist_ok=True)
    todo = [(out, D, a, b, ga, gb) for a, ga in enumerate(A(D), 1) for b, gb in enumerate(B(D), 1)]
    if len(sys.argv) > 4: todo = random.Random(int(sys.argv[5])).sample(todo, min(len(todo), int(sys.argv[4])))
    with Pool(jobs) as p:
        for r in p.imap_unordered(case, todo): print(time.strftime('[%Y-%m-%d %H:%M:%S]'), f'D {D}', r, flush=True)
