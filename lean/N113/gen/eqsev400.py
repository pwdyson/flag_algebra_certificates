#!/usr/bin/env python3
"""eqsev400.py WINDOWS9.g6 OUTDIR [--count] -- everything after the tables (EqvTab, ninetabeq7_400.py) for N_7 <= 400: classes on 1..8 vertices without a regular induced subgraph on exactly 7
vertices, up to complement (EqvCls), hints + coverage checks 7 -> 8 (EqvHintsA<k>, EqvCovA<k>) and 8 -> 9 (EqvHintsB<k>, EqvCovB<k>), window checks (EqvWin<k>), EqvMain."""
import sys, time
from itertools import combinations, permutations, product
from multiprocessing import Pool
wins, out = sys.argv[1:3]; NA, NB, NW = 8, 48, 144
TR = [[(i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i) if i != j else 0 for j in range(9)] for i in range(9)]
SUB = [[(s, sum(1 << v for v in s)) for m in (7,) for s in combinations(range(n), m)] for n in range(10)]
def rows_of(c, n):
    r = [0] * n
    for i in range(1, n):
        for j in range(i):
            if c >> TR[i][j] & 1: r[i] |= 1 << j; r[j] |= 1 << i
    return r
def regular(r, n):
    for s, M in SUB[n]:
        d = (r[s[0]] & M).bit_count()
        if all((r[v] & M).bit_count() == d for v in s): return s
def canon(r, n):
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
def cls(c, n):
    """(key, order, flip)"""
    r = rows_of(c, n); f = (1 << n) - 1; k, o = canon(r, n); k2, o2 = canon([f ^ 1 << v ^ x for v, x in enumerate(r)], n); return (k, o, 0) if k <= k2 else (k2, o2, 1)
def ext(x):
    a, n = x; R = []
    for m in range(1 << n):
        c = a | m << n * (n - 1) // 2; s = regular(rows_of(c, n + 1), n + 1)
        R.append((None, list(s) + [v for v in range(n + 1) if v not in s], len(s)) if s else cls(c, n + 1))
    return R
def code(s): b = ''.join(format(ord(x) - 63, '06b') for x in s[1:]); return sum(int(b[k]) << k for k in range(36))
NP = 17
JOIN = '\nopen Lean Elab Term in\n/-- One number from the parts, 8,192 windows each: Lean reads a very long number slowly. -/\nelab "joined" : term => return mkRawNatLit (' + ' + '.join(f'part{p} <<< {36 * 8192 * p}' for p in range(NP)) + ')\n\ndef cls9 : Nat := joined\n\n'
def main():
    W = [code(s.strip()) for s in open(wins)]; t0 = time.time(); key = {}; tab = {1: [0]}; hints = {}; used = set()
    with Pool(6) as P:
        for i, x in enumerate(P.starmap(cls, [(c, 9) for c in W], 64)): assert x[0] not in key; key[x[0]] = (i, x[1], x[2])
        for n in range(1, 9):
            nxt = {}; hs = []
            for R in P.imap(ext, [(a, n) for a in tab[n]], 8):
                H = 0
                for m, (k, o, f) in enumerate(R):
                    if k is None: idx = (32752 if n < 8 else 262080) + f; f = 0
                    elif n < 8: idx = nxt.setdefault(k, len(nxt))
                    else:
                        idx, w, g = key[k]; f ^= g; q = [0] * 9; used.add(idx)
                        for y in range(9): q[w[y]] = o[y]
                        o = q
                    H |= (idx | f << 15 | sum(v << 3 * y for y, v in enumerate(o)) << 16) << 40 * m if n < 8 else (idx | f << 18 | sum(v << 4 * y for y, v in enumerate(o)) << 19) << 56 * m
                hs.append(H)
            hints[n] = hs; tab[n + 1] = list(nxt)
    n8 = len(tab[8]); print('classes', [len(tab[n]) for n in range(1, 9)], len(W), 'windows, reached', len(used), f'{time.time() - t0:.0f} s'); assert len(W) <= 8192 * NP and len(used) == len(W) and n8 < 32752
    if '--count' in sys.argv: return
    w = lambda name, s: open(f'{out}/{name}.lean', 'w').write(s); head = '\n/-! Written by `gen/eqsev400.py`. -/\n\nnamespace N113.Eqv\n\n'; end = '\nend N113.Eqv\n'; opt = 'open Wide18\n\nset_option maxRecDepth 100000\n\n'
    lst = lambda xs: '[' + ',\n  '.join(map(hex, xs)) + ']\n'
    w('EqvCls', 'import Lean\n' + head + '/-- A regular set of exactly seven vertices. -/\ndef allowEqv (m _ : Nat) : Bool := Nat.beq 7 m\n\n' + ''.join(f'def cls{n} : Nat := {hex(sum(c << 28 * i for i, c in enumerate(tab[n])))}\n' for n in range(1, 9))
      + ''.join(f'def part{p} : Nat := {hex(sum(c << 36 * i for i, c in enumerate(W[8192 * p:8192 * (p + 1)])))}\n' for p in range(NP)) + JOIN + ''.join(f'def hints{n} : List Nat := ' + lst(hints[n]) for n in range(1, 7)) + end)
    cov = {'A': [], 'B': []}
    for L, n, K, ok, T, cnt in (('A', 7, NA, 'okClasses', 'cls7 cls8', n8), ('B', 8, NB, 'okClasses9', 'cls8 cls9', len(W))):
        B = -(-len(hints[n]) // K); B += B % 2
        for k in range(K):
            lo, hi = k * B, min(len(hints[n]), (k + 1) * B); w(f'EqvHints{L}{k}', head[1:] + f'def hints{L}{k} : List Nat := ' + lst(hints[n][lo:hi]) + end)
            s = f'import N113.Wide18Cov\nimport N113.EqvCls\nimport N113.EqvHints{L}{k}\n' + head + opt
            for a in range(lo, hi, 2): z = min(2, hi - a); cov[L].append((a, z)); s += f'theorem cov{L}_{a} : {ok} allowEqv true {T} {cnt} {n} {a} ((hints{L}{k}.drop {a - lo}).take {z}) = true := by decide +kernel\n'
            w(f'EqvCov{L}{k}', s + end)
    win = []; step = -(-len(W) // NW); step += -step % 4
    for k in range(NW):
        s = 'import N113.EqvCheck\n' + head + 'set_option maxRecDepth 100000\n\n'
        for a in range(k * step, min(len(W), (k + 1) * step), 4): z = min(4, len(W) - a); win.append((a, z)); s += f'theorem win_{a} : checkFrom {a} {z} = true := by decide +kernel\n'
        w(f'EqvWin{k:02d}', s + end)
    src = open('N113/In17Check.lean').read().replace('import N113.In17Tab\nimport N113.In17Cls\n', 'import N113.EqvTab\nimport N113.EqvCls\nimport N113.NineCompl\n').replace('nine17.py', 'eqsev400.py').replace('N113.In17', 'N113.Eqv').replace('import N113.NineCov\n', 'import N113.Wide18Cov\nimport N113.Score400\n').replace('Nine.entry9', 'Wide18.entry9').replace('Nine.check', 'Nine400.check')
    w('EqvCheck', src.replace(end, '\n/-- One table serves a graph and its complement. -/\ntheorem rev : ∀ r < 1024, Nine.revOk labels r = true := fun r h =>\n  Nine.revsOk_spec (tr := labels) (s := 0) (n := 1024) (by decide +kernel) r (Nat.zero_le r) (by omega)\n' + end))
    s = 'import N113.EqvCheck\n' + ''.join(f'import N113.EqvCov{L}{k}\n' for L, K in (('A', NA), ('B', NB)) for k in range(K)) + ''.join(f'import N113.EqvWin{k:02d}\n' for k in range(NW)) + head + 'open Finset RegularCert\nopen N46 (HoldsN)\n\nset_option maxRecDepth 100000\n\n'
    for n in range(1, 7): s += f'theorem small{n} : okClasses allowEqv true cls{n} cls{n + 1} {len(tab[n + 1])} {n} 0 hints{n} = true := by decide +kernel\n'
    for L, nine, T, cnt, n in (('A', '', 'cls7 cls8', n8, 7), ('B', '9', 'cls8 cls9', len(W), 8)):
        S = f'{"Wide18." if nine else ""}Settled{nine} allowEqv true {T} {cnt} {n} i'; s += f'\ntheorem c{L}0 : ∀ i < 0, {S} := fun i h => absurd h (Nat.not_lt_zero i)\n'
        for a, z in cov[L]: s += f'theorem c{L}{a + z} : ∀ i < {a + z}, {S} := below c{L}{a} ({"Wide18." if nine else ""}okClasses{nine}_spec cov{L}_{a})\n'
    s += '\ntheorem w0 : ∀ i < 0, Nine400.check labels vecs (Wide18.entry9 cls9 i) = true := fun i h => absurd h (Nat.not_lt_zero i)\n'
    for a, z in win: s += f'theorem w{a + z} : ∀ i < {a + z}, Nine400.check labels vecs (Wide18.entry9 cls9 i) = true := below w{a} (checkFrom_spec win_{a})\n'
    s += '''
variable {V : Type*}

theorem bad_seven {G : SimpleGraph V} (h : Bad allowEqv G) : HasReg G 7 := by
  obtain ⟨S, d, a, r⟩ := h
  exact ⟨S, (Nat.eq_of_beq_eq_true a).symm, d, fun v hv => by convert r v hv⟩

theorem bad_compl {G : SimpleGraph V} (h : Bad allowEqv Gᶜ) : Bad allowEqv G := by
  obtain ⟨S, c, r⟩ := bad_seven h
  have := RegularOn.compl r
  rw [compl_compl] at this
  obtain ⟨d, hd⟩ := this
  exact ⟨S, d, by show Nat.beq 7 S.card = true; rw [c]; rfl, fun v hv => by convert hd v hv⟩

theorem cov9 (G : SimpleGraph V) : Wide18.Cov9 allowEqv true G 9 cls9 @NW@ := by
  have co : true = true → Bad allowEqv Gᶜ → Bad allowEqv G := fun _ => bad_compl
  have all : ∀ {T0 T cnt n c : ℕ} {l : List ℕ}, okClasses allowEqv true T0 T cnt n 0 l = true → l.length = c → ∀ i < c, Settled allowEqv true T0 T cnt n i :=
    fun h e i hi => okClasses_spec h i (Nat.zero_le _) (by omega)
  have s1 : Cov allowEqv true G 1 cls1 1 := Cov.one G (by decide +kernel)
''' + ''.join(f'  have s{n + 1} := s{n}.step co (by norm_num) (all small{n} (by decide +kernel))\n' for n in range(1, 7)) + '''  have s8 := s7.step co (by norm_num) cA@N7@
  exact Wide18.step9 co (by norm_num) s8 cB@N8@

/-- **Every graph on 400 vertices has a regular induced subgraph on exactly seven vertices.** -/
theorem N7_le_400 (H : SimpleGraph (Fin 400)) : HasReg H 7 := by
  obtain ⟨U, hU, pos⟩ := Nine400.exists_window labels vecs H
  have cU := (mem_powersetCard.1 hU).2
  let e : Fin 9 → Fin 400 := fun i => U.orderEmbOfFin cU i
  have ran : ∀ v, (∃ x, e x = v) ↔ v ∈ U := fun v => by
    have := U.range_orderEmbOfFin cU
    rw [← mem_coe, ← this]; rfl
  have img : ∀ e' : Fin 9 → Fin 400, (∀ v, (∃ x, e' x = v) ↔ ∃ x, e x = v) → univ.image e' = U := fun e' h1 => by
    ext v; rw [← ran v, ← h1 v]; simp
  rcases cov9 H e (U.orderEmbOfFin cU).injective with r | ⟨i, hi, e', inj, h1, -, h2⟩ | ⟨-, i, hi, e', inj, h1, -, h2⟩
  · exact bad_seven r
  · have := Nine400.score_neg good inj h2 (w@NW@ i hi)
    rw [img e' h1] at this
    exact absurd pos (not_le.2 this)
  · have := Nine400.score_neg good inj h2 (w@NW@ i hi)
    rw [img e' h1, Nine400.Fv_compl rev] at this
    exact absurd pos (not_le.2 this)

end N113.Eqv

#print axioms N113.Eqv.N7_le_400
'''.replace('@NW@', str(len(W))).replace('@N7@', str(len(tab[7]))).replace('@N8@', str(n8))
    s = s.replace('@NW@', str(len(W))); assert '@' not in s; w('EqvMain', s)
if __name__ == '__main__': main()
