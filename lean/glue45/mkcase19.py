"""mkcase19.py CNF TAGS LRAT OUT [BAD] -- one refuted gluing case as data for `Rup.run` (GlueSat.lean). CNF, TAGS from gluecnf (largest degree HI = d - 1), LRAT from cadical --lrat --no-binary.
The proof is trimmed; clauses are written over all pairs of the n vertices (literal b (b-1) + 2 a + (0 edge, 1 no edge)), so that they do not depend on the case.
OUT (binary): numbers as length in bytes (4) + bytes, little endian, in this order: n, d, D, k1, k2, k3, k4, e; then the lists es, ns, l6, l4, l5, ld, ll as count + numbers.
BAD (tests): 'hint' changes one hint of a late lemma; 'clause' removes one literal of an original clause; 'edge' turns the first known edge into a non-edge."""
import sys, os
cnf, tags, lrat, out = sys.argv[1:5]; bad = sys.argv[5] if len(sys.argv) > 5 else ''
q = 18; PAD = int(os.environ.get('PAD', '1'))
regs = []                                                  # labelled regular graphs on 6 vertices, bits in g6 order; same order as Tables.lean
P6 = [(a, b) for b in range(6) for a in range(b)]
def patterns():
    r = []
    for x in range(1 << 15):
        g = [0] * 6
        for k, (a, b) in enumerate(P6):
            if x >> k & 1: g[a] += 1; g[b] += 1
        if len(set(g)) == 1: r.append(''.join(str(x >> k & 1) for k in range(15)))
    return r
regs = patterns(); assert len(regs) == 172; rix = {s: i for i, s in enumerate(regs)}
var = {}; es = []; ns = []; tag = []; nmax = 0
for l in open(tags):
    t = l.split()
    if t[0] == 'v': var[int(t[1])] = (int(t[2]), int(t[3]))
    elif t[0] in 'en': (es if t[0] == 'e' else ns).append((int(t[1]), int(t[2])))
    else: tag.append(l)
    if t[0] in 'ven': nmax = max(nmax, int(t[-1]))
n = nmax + 1; K = n * (n - 1); W = K + 1
plit = lambda a, b, bit: b * (b - 1) + 2 * a + bit
sl = lambda x: plit(*var[abs(x)], int(x < 0))             # solver literal -> literal
lem = {}; order = []; no = len(tag)
for l in open(lrat):
    t = l.split()
    if t[1] == 'd': continue
    i = int(t[0]); r = [int(x) for x in t[1:]]; z = r.index(0); lem[i] = (r[:z], r[z + 1:-1]); order.append(i)
    if z == 0: last = i; break
need = {last}; used = set()
for i in reversed(order):
    if i in need:
        for h in lem[i][1]: (need if h in lem else used).add(h)
L = [i for i in order if i in need]
X = set(plit(a, b, 1) for a, b in es) | set(plit(a, b, 0) for a, b in ns)
def decode(l):
    """tag -> kind, number for the list, clause"""
    t = l.split()
    if t[0] == 's':
        m = int(t[1]); v = [int(x) for x in t[2:2 + m]]; bits = t[2 + m]
        c = [plit(v[a], v[b], int(s)) for (a, b), s in zip(((a, b) for b in range(m) for a in range(b)), bits)]
        k = {6: 0, 4: 1, 5: 2}[m]; p = rix[bits] if m == 6 else 172 if m == 4 else 173
        assert m == 6 or bits == ('1' * 6 if m == 4 else '0' * 10)
        return k, p | sum(x << (8 + 5 * i) for i, x in enumerate(v)), c
    v = int(t[1]); u = [int(x) for x in t[2:]]
    return 3, v | sum(x << (8 + 5 * i) for i, x in enumerate(u)), [plit(min(v, w), max(v, w), 1) for w in u]
seg = [[], [], [], []]; d = 0
for h in used:
    k, x, c = decode(tag[h - 1]); seg[k].append((x, h, frozenset(c)))
    if k == 3: d = len(c)
if not d: d = 1 + max(int(l.split()[2]) if l[0] == '?' else len(l.split()) - 3 for l in tag if l[0] == 'd') if any(l[0] == 'd' for l in tag) else 0
cl = {}; ix = {}; codes = []; ends = []; k = 0
for s in seg:
    s.sort(); lst = []; prev = None
    for x, h, c in s:
        if x != prev: lst.append(x); k += 1; prev = x      # the same set can appear once only
        ix[h] = k - 1; cl[h] = c
    codes.append(lst); ends.append(k)
for i in L: ix[i] = k; cl[i] = frozenset(sl(x) for x in lem[i][0]); k += 1
neg = lambda l: l ^ 1
mask = lambda c: sum(1 << l for l in c)
slots = {ix[h]: mask(c) for h, c in cl.items()}
if bad == 'clause': j = ix[seg[0][0][1]]; slots[j] &= slots[j] - 1
D = int(''.join(format(slots[j], f'0{W}b') for j in reversed(range(k))), 2)
rows = []; nh = 0; nw = 0
for w, i in enumerate(L):
    F = set(cl[i]) | X; h = 0; m = 0
    for c in lem[i][1]:
        r = [x for x in cl[c] if x not in F]
        if len(r) > 1: raise SystemExit(f'hint not unit in {i}')
        if r and neg(r[0]) in F: continue
        j = ix[c]
        if bad == 'hint' and w == len(L) - 2 and m == 0: j = (j + 1) % 5
        h |= j << (q * m); m += 1
        if not r: break
        F.add(neg(r[0]))
    else: raise SystemExit(f'no conflict in {i}')
    while m % PAD: h |= j << (q * m); m += 1              # the last clause again: number of hints a multiple of PAD
    if m > 128: raise SystemExit(f'{m} hints in lemma {i}')
    rows.append(m | (m - 1).bit_length() << 8 | mask(F) << 16 | h << (16 + W)); nh += m
assert k < 1 << (q - 1)
if bad == 'edge': ns.append(es.pop(0))
N = lambda x: (lambda b: len(b).to_bytes(4, 'little') + b)(x.to_bytes((x.bit_length() + 7) // 8, 'little'))
pr = lambda l: [32 * b + a for a, b in l]
with open(out, 'wb') as f:
    for x in (n, d, D, *ends, k): f.write(N(x))
    for l in (pr(es), pr(ns), *codes, rows): f.write(N(len(l)) + b''.join(map(N, l)))
print(f'{len(order)} lemmas in the proof, {len(L)} kept, {nh} hints, {ends[-1]} original clauses {[len(c) for c in codes]}, W {W}, {f.name} {sum(len(N(r)) for r in rows) / 1e6 + W * k / 8e6:.2f} MB')
