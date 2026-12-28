#!/usr/bin/env python3
"""nine17.py WINDOWS9.g6 OUTDIR [SAMPLE] -- everything after the tables for the cap 16: OUTDIR/In17Cls.lean (window table), In17Hints<k> + In17Cov<k> (every extension of a class on
8 vertices, from CapTab's cls8, is a window or has a regular subgraph that counts), In17Win<k> (window checks), In17Main (theorem cap16). With SAMPLE only the first classes are timed."""
import sys, re, time
from itertools import combinations, permutations, product
from multiprocessing import Pool
wins, out = sys.argv[1:3]; SAMPLE = int(sys.argv[3]) if len(sys.argv) > 3 else 0; NH, NW = 16, 24
TR = [[(i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i) if i != j else 0 for j in range(9)] for i in range(9)]
OK = lambda m, d: m >= 7 or m >= 4 and d == 2 or m >= 6 and d <= 1          # allowCap
SUB = [(s, sum(1 << v for v in s)) for m in range(4, 10) for s in combinations(range(9), m)]
def rows_of(c, n=9):
    r = [0] * n
    for i in range(1, n):
        for j in range(i):
            if c >> TR[i][j] & 1: r[i] |= 1 << j; r[j] |= 1 << i
    return r
def regular(r):
    for s, M in SUB:
        d = (r[s[0]] & M).bit_count()
        if OK(len(s), d) and all((r[v] & M).bit_count() == d for v in s): return s
def canon(r, n=9):
    """(smallest code, order) over the orders compatible with a refined colouring; twins keep their order"""
    col = [x.bit_count() for x in r]
    while True:
        new = [(col[v], tuple(sorted(col[u] for u in range(n) if r[v] >> u & 1))) for v in range(n)]
        rk = {k: i for i, k in enumerate(sorted(set(new)))}; new = [rk[k] for k in new]
        if len(set(new)) == len(set(col)): break
        col = new
    col = new; best = None; tw = [(u, v) for u in range(n) for v in range(u + 1, n) if (r[u] ^ r[v]) & ~(1 << u | 1 << v) == 0]
    cells = [[q for q in permutations([v for v in range(n) if col[v] == k]) if all(q.index(u) < q.index(v) for u, v in tw if u in q and v in q)] for k in range(max(col) + 1)]
    for q in product(*cells):
        o = [v for x in q for v in x]; d = 0
        for i in range(1, n):
            ri = r[o[i]]
            for j in range(i): d |= (ri >> o[j] & 1) << TR[i][j]
        if best is None or d < best[0]: best = (d, o)
    return best
def ext(a):
    R = []
    for m in range(256):
        r = rows_of(a | m << 28); s = regular(r); R.append((None, list(s) + [v for v in range(9) if v not in s], len(s)) if s else canon(r))
    return R
def code(s): b = ''.join(format(ord(x) - 63, '06b') for x in s[1:]); return sum(int(b[k]) << k for k in range(36))
def can1(c): return canon(rows_of(c))
def main():
    W = [code(s.strip()) for s in open(wins)]; t = open(f'{out}/CapTab.lean').read(); c8 = int(re.search(r'def cls8 : Nat := (0x[0-9a-f]+|\d+)', t).group(1), 0); A = [c8 >> 28 * i & (1 << 28) - 1 for i in range(1807)]
    t0 = time.time()
    with Pool(6) as P:
        if SAMPLE: P.map(can1, W[::50]); print(f'{len(W[::50])} windows {time.time() - t0:.1f} s'); t0 = time.time(); P.map(ext, A[::1807 // SAMPLE], 1); print(f'{len(A[::1807 // SAMPLE])} classes {time.time() - t0:.1f} s'); return
        key = {}
        for i, (k, o) in enumerate(P.map(can1, W, 64)): assert k not in key; key[k] = (i, o)
        hints = []; used = set(); bad = 0
        for R in P.imap(ext, A, 8):
            H = 0
            for m, x in enumerate(R):
                if x[0] is None: o = x[1]; idx = 65520 + x[2]; bad += 1
                else:
                    i, w = key[x[0]]; idx = i; used.add(i); q = [0] * 9          # window i relabelled by w = this graph relabelled by its order
                    for y in range(9): q[w[y]] = x[1][y]
                    o = q
                H |= (idx | sum(v << 4 * y for y, v in enumerate(o)) << 17) << 56 * m
            hints.append(H)
    print(f'{len(W)} windows, {len(used)} reached, {bad} of {256 * len(A)} extensions regular, {time.time() - t0:.0f} s')
    w = lambda name, s: open(f'{out}/{name}.lean', 'w').write(s); head = '\n/-! Written by `gen/nine17.py`. -/\n\nnamespace N113.In17\n\n'
    w('In17Cls', '/-! The 10,650 windows on nine vertices, 36 bits each; written by `gen/nine17.py`; nothing here has to be trusted. -/\n\nnamespace N113.In17\n\ndef cls9 : Nat := ' + hex(sum(c << 36 * i for i, c in enumerate(W))) + '\n\nend N113.In17\n')
    cov, win = [], []; step = -(-len(A) // NH); step += step % 2
    for k in range(NH):
        lo, hi = k * step, min(len(A), (k + 1) * step); w(f'In17Hints{k}', head[1:] + f'def hints{k} : List Nat := [' + ',\n  '.join(map(hex, hints[lo:hi])) + ']\n\nend N113.In17\n'); s = f'import N113.NineCov\nimport N113.CapTab\nimport N113.In17Cls\nimport N113.In17Hints{k}\n' + head + 'open Nine\n\nset_option maxRecDepth 100000\n\n'
        for a in range(lo, hi, 2): n = min(2, hi - a); cov.append((a, n)); s += f'theorem cov_{a} : okClasses9 allowCap false Cap.cls8 cls9 {len(W)} 8 {a} ((hints{k}.drop {a - lo}).take {n}) = true := by decide +kernel\n'
        w(f'In17Cov{k}', s + '\nend N113.In17\n')
    step = -(-len(W) // NW); step += -step % 4
    for k in range(NW):
        s = 'import N113.In17Tab\nimport N113.In17Cls\nimport N113.In17Check\n' + head + 'set_option maxRecDepth 100000\n\n'
        for a in range(k * step, min(len(W), (k + 1) * step), 4): n = min(4, len(W) - a); win.append((a, n)); s += f'theorem win_{a} : checkFrom {a} {n} = true := by decide +kernel\n'
        w(f'In17Win{k:02d}', s + '\nend N113.In17\n')
    w('In17Check', f'''import N113.In17Tab
import N113.In17Cls
import N113.NineCov
''' + head + '''open N46 (force force_eq)

/-- Windows `start, .., start + n - 1`. -/
def checkFrom (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (Nine.entry9 cls9 (Nat.add start n)) (fun a => Nine.check labels vecs a) && checkFrom start n

theorem checkFrom_spec {s n : ℕ} (h : checkFrom s n = true) : ∀ i, s ≤ i → i < s + n → Nine.check labels vecs (Nine.entry9 cls9 i) = true := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    rw [checkFrom, force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < Nat.succ (s + n) from h2) with hi | rfl
    · exact ih h.2 i h1 hi
    · exact h.1

theorem below {P : ℕ → Prop} {a b : ℕ} (h : ∀ i < a, P i) (h' : ∀ i, a ≤ i → i < b → P i) : ∀ i < b, P i := fun i hi =>
  if q : i < a then h i q else h' i (by omega) hi

end N113.In17
''')
    s = 'import N113.CapMain\n' + ''.join(f'import N113.In17Cov{k}\n' for k in range(NH)) + ''.join(f'import N113.In17Win{k:02d}\n' for k in range(NW)) + head + 'open Finset RegularCert\nopen N46 (HoldsN)\n\nset_option maxRecDepth 100000\n\n'
    s += f'theorem c0 : ∀ i < 0, Nine.Settled9 allowCap false Cap.cls8 cls9 {len(W)} 8 i := fun i h => absurd h (Nat.not_lt_zero i)\n'
    for a, n in cov: s += f'theorem c{a + n} : ∀ i < {a + n}, Nine.Settled9 allowCap false Cap.cls8 cls9 {len(W)} 8 i := below c{a} (Nine.okClasses9_spec cov_{a})\n'
    s += '\ntheorem w0 : ∀ i < 0, Nine.check labels vecs (Nine.entry9 cls9 i) = true := fun i h => absurd h (Nat.not_lt_zero i)\n'
    for a, n in win: s += f'theorem w{a + n} : ∀ i < {a + n}, Nine.check labels vecs (Nine.entry9 cls9 i) = true := below w{a} (checkFrom_spec win_{a})\n'
    s += f'''
theorem cov9 {{V : Type*}} (G : SimpleGraph V) : Nine.Cov9 allowCap false G 9 cls9 {len(W)} :=
  Nine.step9 (fun h => absurd h (by simp)) (by norm_num) (Cap.cov8 G) c{len(A)}

theorem bad17 (H : SimpleGraph (Fin 17)) : Bad allowCap H := by
  obtain ⟨U, hU, pos⟩ := Nine.exists_window labels vecs H
  have cU := (mem_powersetCard.1 hU).2
  let e : Fin 9 → Fin 17 := fun i => U.orderEmbOfFin cU i
  have ran : ∀ v, (∃ x, e x = v) ↔ v ∈ U := fun v => by
    have := U.range_orderEmbOfFin cU
    rw [← mem_coe, ← this]; rfl
  rcases cov9 H e (U.orderEmbOfFin cU).injective with r | ⟨i, hi, e', inj, h1, -, h2⟩ | ⟨h, -⟩
  · exact r
  · have img : univ.image e' = U := by
      ext v; rw [← ran v, ← h1 v]; simp
    have := Nine.score_neg good inj h2 (w{len(W)} i hi)
    rw [img] at this
    exact absurd pos (not_le.2 this)
  · exact absurd h (by simp)

/-- **A triangle has at most 16 common non-neighbours**, in a graph without a regular induced subgraph on seven or more vertices. -/
theorem cap16 {{V : Type*}} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (no : ¬ HasRegGE G 7) {{S : Finset V}} (hS : G.IsNClique 3 S) :
    (nonNbr G S).card ≤ 16 := by
  by_contra! big
  obtain ⟨T, sub, cT⟩ := exists_subset_card_eq (s := nonNbr G S) (n := 17) big
  let f : Fin 17 ↪ V := (T.equivFinOfCardEq cT).symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine no (reg_of_badCap hS f (fun x => ?_) (bad17 (G.comap f)))
  exact mem_nonNbr.1 (sub ((T.equivFinOfCardEq cT).symm x).2)

end N113.In17

#print axioms N113.In17.cap16
'''
    w('In17Main', s)
if __name__ == '__main__': main()
