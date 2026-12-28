#!/usr/bin/env python3
"""lists44.py OUTDIR [TRIES] [--count] -- ge6(4,4) = 13 by complete lists with TreeCov.lean: the graphs on 1..12 vertices without a clique or an independent set of four vertices or a regular
induced subgraph on six or more, up to complement, each with an order of its vertices that keeps its decision tree small (TRIES random orders, then swaps); hints; no graph on 13 is left.
Writes GfaCls, GfaCov<k> (hints and checks) and GfaMain. The counts are compared with those of a separate search. Run from the folder above N113.
The proof in the repository was made with TRIES = 10, the default; another value gives other files, all of which must then be compiled together."""
import random, sys, time
from itertools import combinations
from multiprocessing import Pool
out = sys.argv[1]; TRIES = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2].isdigit() else 10; X = 'Gfa'; TOP = 13; CHUNK = 60000        # leaves in one file
OK = lambda m, d: m == 4 and d in (0, 3) or m >= 6
TRI = [[(i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i) if i != j else 0 for j in range(TOP)] for i in range(TOP)]
pairs = lambda n: n * (n - 1) // 2
def rows_of(c, n):
    r = [0] * n
    for i in range(1, n):
        for j in range(i):
            if c >> TRI[i][j] & 1: r[i] |= 1 << j; r[j] |= 1 << i
    return r
def code_of(r, o):
    d = 0
    for i in range(1, len(o)):
        ri = r[o[i]]
        for j in range(i): d |= (ri >> o[j] & 1) << TRI[i][j]
    return d
def refine(r, cells):
    """equitable refinement of an ordered partition (list of vertex lists)"""
    while True:
        ms = [sum(1 << v for v in c) for c in cells]; new = []
        for c in cells:
            if len(c) == 1: new.append(c); continue
            g = {}
            for v in c: g.setdefault(tuple((r[v] & m).bit_count() for m in ms), []).append(v)
            new += [g[k] for k in sorted(g)]
        if len(new) == len(cells): return new
        cells = new
def canon(r):
    """(smallest code, order) over the leaves of individualisation and refinement"""
    n = len(r); best = [None, None]
    def go(cells):
        cells = refine(r, cells); k = min((i for i, c in enumerate(cells) if len(c) > 1), key=lambda i: len(cells[i]), default=None)
        if k is None:
            o = [c[0] for c in cells]; d = code_of(r, o)
            if best[0] is None or d < best[0]: best[:] = [d, o]
            return
        seen = []
        for v in cells[k]:
            if any((r[u] ^ r[v]) & ~(1 << u | 1 << v) == 0 for u in seen): continue        # twins give the same codes
            seen.append(v); go(cells[:k] + [[v], [u for u in cells[k] if u != v]] + cells[k + 1:])
    go([list(range(n))]); return best
def cls(r):
    """(key, order, flip): the smaller of the codes of the graph and its complement"""
    n = len(r); f = (1 << n) - 1; k, o = canon(r); k2, o2 = canon([f ^ 1 << v ^ x for v, x in enumerate(r)]); return (k, o, 0) if k <= k2 else (k2, o2, 1)
def patterns(r):
    """(neighbours, non-neighbours) of the new vertex that complete a set that counts"""
    n = len(r); P = []
    for M in range(1, 1 << n):
        m = M.bit_count() + 1
        if m != 4 and m < 6: continue
        ds = [((r[v] & M).bit_count(), v) for v in range(n) if M >> v & 1]; lo = min(ds)[0]; hi = max(ds)[0]
        if hi - lo > 1: continue
        for d in ((hi, hi + 1) if hi == lo else (hi,)):
            C = sum(1 << v for x, v in ds if x == d - 1)
            if C.bit_count() == d and OK(m, d): P.append((C, M & ~C))
    U = {}                                                      # only patterns without a smaller one inside
    for a, b in sorted(P, key=lambda q: (q[0] | q[1]).bit_count()):
        if not any(c & ~a == 0 and d & ~b == 0 for c, d in U): U[a, b] = 1
    return list(U)
def tree(n, P, o, want):
    """leaves of the tree of the order o: their number, or a list (depth, neighbours, closing pattern or None)"""
    pos = [0] * n
    for i, v in enumerate(o): pos[v] = i
    B = [[] for _ in range(n)]
    for a, b in P: B[max(pos[v] for v in range(n) if (a | b) >> v & 1)].append((a, b))
    cnt = 0; L = []; st = [(0, 0, 0, None)]
    while st:
        k, a, b, c = st.pop()
        if c or k == n: cnt += 1; want and L.append((k, a, c)); continue
        v = 1 << o[k]
        for a2, b2 in ((a | v, b), (a, b | v)): st.append((k + 1, a2, b2, next(((p, q) for p, q in B[k] if p & ~a2 == 0 and q & ~b2 == 0), None)))       # non-neighbour first
    return L if want else cnt
def prepare(key):
    """from a canonical code: the order with a small tree, the entry of the list, the leaves (closed: a hint; open: the graph up to complement)"""
    c, n = key; r = rows_of(c, n); P = patterns(r); rnd = random.Random(c); best = None
    for t in range(TRIES):
        o = rnd.sample(range(n), n); x = tree(n, P, o, 0)
        if best is None or x < best[0]: best = (x, o)
    imp = n > 3
    while imp:
        imp = False
        for i, j in combinations(range(n), 2):
            o = list(best[1]); o[i], o[j] = o[j], o[i]; x = tree(n, P, o, 0)
            if x < best[0]: best = (x, o); imp = True
    o = best[1]; pos = [0] * n; L = []
    for i, v in enumerate(o): pos[v] = i
    mv = lambda m: sum(1 << pos[v] for v in range(n) if m >> v & 1)
    e = code_of(r, o); re = rows_of(e, n)
    for k, a, pat in tree(n, P, o, 1):
        if pat:
            S = [pos[v] for v in range(n) if (pat[0] | pat[1]) >> v & 1]; N = k + 1 if k < n else n + 1; assert max(S) < k
            q = S + [k]; q += [v for v in range(N) if v not in q]; L.append((k, 65520 + len(S) + 1, 0, q))
        else:
            m = mv(a); L.append((k, None, cls([x | (m >> v & 1) << n for v, x in enumerate(re)] + [m])))
    kk, w, fl = cls(re); assert kk == c
    return e, w, fl, L                                          # w: entry relabelled by w (complemented first if fl) = the canonical code
def main():
    t0 = time.time(); lists = {1: [0]}; ent = {}; tot = {}; hints = {}
    data = {2: 2, 3: 4, 4: 9, 5: 24, 6: 78, 7: 316, 8: 1513, 9: 6725, 10: 16550, 11: 10102, 12: 566}      # graphs per order, from a separate search
    with Pool(7) as pool:
        prev = None
        for n in range(1, TOP):
            res = pool.map(prepare, [(c, n) for c in lists[n]], 4); ent[n] = [x[0] for x in res]
            if prev: hints[n - 1] = finish(prev, lists[n], res, n)
            nxt = {}
            for x in res:
                for lf in x[3]:
                    if lf[1] is None: nxt.setdefault(lf[2][0], len(nxt))
            lists[n + 1] = list(nxt); tot[n] = sum(len(x[3]) for x in res); prev = res
            f = (1 << pairs(n + 1)) - 1; self_c = sum(canon(rows_of(f ^ c, n + 1))[0] == c for c in lists[n + 1]) if n + 1 < 12 else None
            print(f'order {n}: {len(res)} classes, {tot[n]} leaves ({tot[n] / len(res):.1f} each), {time.time() - t0:.0f} s; next order {len(nxt)} classes', end='', flush=True)
            print(f', {2 * len(nxt) - self_c} graphs' + ('' if n + 1 not in data else ', as in the separate search' if data[n + 1] == 2 * len(nxt) - self_c else f', DIFFERS from data: {data[n + 1]}') if self_c is not None else '', flush=True)
        assert not lists[TOP]; hints[TOP - 1] = finish(prev, [], [], TOP)
    print(f'{sum(tot.values())} leaves in all')
    if '--count' in sys.argv: return
    write(ent, hints)
def finish(prev, lst, res, n):
    """the hints of order n - 1, now that the entries of order n are known: a list per class"""
    idx = {c: i for i, c in enumerate(lst)}; H = []
    for x in prev:
        h = 0
        for s, lf in enumerate(x[3]):
            k = lf[0]
            if lf[1] is not None: i, fl, q = lf[1], 0, lf[3]
            else:
                key, o, f1 = lf[2]; i = idx[key]; _, w, f2, _ = res[i]; fl = f1 ^ f2; q = [0] * n        # the graph by o = the entry by w
                for y in range(n): q[w[y]] = o[y]
            h |= (k | (i | fl << 16 | sum(v << 4 * y for y, v in enumerate(q)) << 17) << 4) << 80 * s
        H.append((h, len(x[3])))
    return H
def write(ent, hints):
    w = lambda name, s: open(f'{out}/{name}.lean', 'w').write(s); head = '\n/-! Written by `gen/lists44.py`. -/\n\nnamespace N113.Gfa\n\n'; end = '\nend N113.Gfa\n'; opt = 'open Tree\n\nset_option maxRecDepth 100000\n\n'
    w('GfaCls', head[1:] + '/-- Size and degree of a regular set that must not occur. -/\ndef allow (m d : Nat) : Bool := (Nat.beq m 4 && (Nat.beq d 0 || Nat.beq d 3)) || Nat.ble 6 m\n\n'
      + ''.join(f'def cls{n} : Nat := {hex(sum(c << 72 * i for i, c in enumerate(ent[n])))}\n' for n in range(1, TOP)) + f'def cls{TOP} : Nat := 0\n' + end)
    files = []; cur = []; size = 0                              # a file: list of (n, first class, hints)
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
        s = f'import N113.TreeCov\nimport N113.GfaCls\n' + head + opt
        for n, a, hs in F:
            s += f'def h{n}_{a} : List Nat := [' + ',\n  '.join(map(hex, hs)) + f']\ntheorem cov{n}_{a} : okClasses9 allow true cls{n} cls{n + 1} {cnt(n + 1)} {n} {a} h{n}_{a} = true := by decide +kernel\n'; done[n].append((a, len(hs)))
        w(f'GfaCov{k:02d}', s + end)
    s = 'import N113.SmallLogic\nimport N113.In17Check\n' + ''.join(f'import N113.GfaCov{k:02d}\n' for k in range(len(files))) + head + 'open Finset RegularCert Tree\nopen In17 (below)\n\nset_option maxRecDepth 100000\n\n'
    for n in range(1, TOP):
        S = f'Settled9 allow true cls{n} cls{n + 1} {cnt(n + 1)} {n} i'; s += f'theorem c{n}_0 : ∀ i < 0, {S} := fun i h => absurd h (Nat.not_lt_zero i)\n'
        for a, z in done[n]: s += f'theorem c{n}_{a + z} : ∀ i < {a + z}, {S} := below c{n}_{a} (okClasses9_spec cov{n}_{a})\n'
    s += '''
variable {V : Type*}

open scoped Classical in
theorem deg_compl {G : SimpleGraph V} {S : Finset V} {d : ℕ} (h : ∀ v ∈ S, (S.filter (G.Adj v)).card = d) : ∀ v ∈ S, (S.filter (Gᶜ.Adj v)).card = S.card - 1 - d := by
  intro v hv
  have s : S.filter (G.Adj v) ⊆ S.erase v := fun x hx => mem_erase.2 ⟨(G.ne_of_adj (mem_filter.1 hx).2).symm, (mem_filter.1 hx).1⟩
  have e : S.filter (Gᶜ.Adj v) = (S.erase v) \\ S.filter (G.Adj v) := by
    ext x
    simp only [mem_filter, SimpleGraph.compl_adj, mem_sdiff, mem_erase]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨Ne.symm b, a⟩, fun h => c h.2⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, Ne.symm a, fun h => c ⟨b, h⟩⟩
  rw [e, card_sdiff_of_subset s, h v hv, card_erase_of_mem hv]

theorem bad_compl {G : SimpleGraph V} (h : Bad allow Gᶜ) : Bad allow G := by
  classical
  obtain ⟨S, d, a, r⟩ := h
  have r' := deg_compl (G := Gᶜ) (S := S) (d := d) (fun v hv => by convert r v hv)
  refine ⟨S, S.card - 1 - d, ?_, fun v hv => Eq.trans (congrArg card (by ext x; simp only [mem_filter, compl_compl])) (r' v hv)⟩
  rw [allow, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at a ⊢
  rcases a with ⟨a, b⟩ | a
  · have c := Nat.eq_of_beq_eq_true a
    refine .inl ⟨a, ?_⟩
    rcases b with b | b <;> have b := Nat.eq_of_beq_eq_true b <;> rw [c, b]
    · exact .inr rfl
    · exact .inl rfl
  · exact .inr a

theorem bad (G : SimpleGraph (Fin 13)) : Bad allow G := by
  have co : true = true → Bad allow Gᶜ → Bad allow G := fun _ => bad_compl
  have s1 : Cov9 allow true G 1 cls1 1 := Cov9.one G (by decide +kernel)
''' + ''.join(f'  have s{n + 1} := step9 co (by norm_num) s{n} c{n}_{cnt(n)}\n' for n in range(1, TOP)) + f'''  rcases s{TOP} id Function.injective_id with r | ⟨i, hi, -⟩ | ⟨-, i, hi, -⟩
  · exact r
  · exact absurd hi (Nat.not_lt_zero i)
  · exact absurd hi (Nat.not_lt_zero i)

/-- **Every graph on 13 vertices has a clique of four vertices, an independent set of four vertices or a regular induced subgraph on at least six vertices.** -/
theorem upper (H : SimpleGraph (Fin 13)) : ¬ H.CliqueFree 4 ∨ ¬ H.IndepSetFree 4 ∨ HasRegGE H 6 := by
  obtain ⟨S, d, a, r⟩ := bad H
  rw [allow, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at a
  rcases a with ⟨a, b | b⟩ | a
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inr (.inl (Small.indep (Nat.eq_of_beq_eq_true a) (fun v hv => by convert r v hv)))
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inl (Small.clique (Nat.eq_of_beq_eq_true a) (fun v hv => by convert r v hv))
  · exact .inr (.inr ⟨S, Nat.le_of_ble_eq_true a, d, fun v hv => by convert r v hv⟩)
'''
    w('GfaMain', s + end + '\n#print axioms N113.Gfa.upper\n'); print(len(files), 'coverage files,', sum(map(len, files)), 'theorems')
if __name__ == '__main__': main()
