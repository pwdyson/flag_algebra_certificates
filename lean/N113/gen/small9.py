#!/usr/bin/env python3
"""small9.py FAMILY WINDOWS9.g6 OUTDIR [--count] -- everything after the tables (<NAME>Tab, ninetabn.py) for an exact value of ge6(r,s) / eq6(r,s) by a one-orientation 9-vertex
certificate: classes on 1..8 vertices (<NAME>Cls), hints and coverage n -> n + 1 for n = 1..8 (<NAME>Hints<k>, <NAME>Cov<k> for 8 -> 9), window checks (<NAME>Win<k>), <NAME>Main (the upper
bound). FAMILY: ge36, eq36, eq44. Made from nine17.py (one orientation, 8 -> 9) and six.py (the small orders)."""
import sys, re, time
from itertools import combinations, permutations, product
from multiprocessing import Pool
fam, wins, out = sys.argv[1:4]
# name, host, (size, degree) that must not occur, the same in Lean, r, s, the statement on the regular set, kind
FAM = {'ge36': ('Gea', 14, lambda m, d: m == 3 and d == 2 or m >= 6, '(Nat.beq m 3 && Nat.beq d 2) || Nat.ble 6 m', 3, 6, 'HasRegGE'),
       'eq36': ('Eqa', 14, lambda m, d: m == 3 and d == 2 or m == 6, '(Nat.beq m 3 && Nat.beq d 2) || Nat.beq m 6', 3, 6, 'HasReg'),
       'ge35': ('Gec', 11, lambda m, d: m == 3 and d == 2 or m == 5 and d == 0 or m >= 6, '(Nat.beq m 3 && Nat.beq d 2) || (Nat.beq m 5 && Nat.beq d 0) || Nat.ble 6 m', 3, 5, 'HasRegGE'),
       'eq35': ('Eqc', 12, lambda m, d: m == 3 and d == 2 or m == 5 and d == 0 or m == 6, '(Nat.beq m 3 && Nat.beq d 2) || (Nat.beq m 5 && Nat.beq d 0) || Nat.beq m 6', 3, 5, 'HasReg'),
       'eq44': ('Eqb', 18, lambda m, d: m == 4 and d in (0, 3) or m == 6, '(Nat.beq m 4 && (Nat.beq d 0 || Nat.beq d 3)) || Nat.beq m 6', 4, 4, 'HasReg')}
NAME, HOST, OK, LEANOK, r_, s_, REG = FAM[fam]; NSP = f'N113.{NAME}'; SC = f'Nine{HOST}'
TR = [[(i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i) if i != j else 0 for j in range(9)] for i in range(9)]
SUB = [[(s, sum(1 << v for v in s)) for m in range(1, n + 1) if any(OK(m, d) for d in range(m)) for s in combinations(range(n), m)] for n in range(10)]
def rows_of(c, n):
    r = [0] * n
    for i in range(1, n):
        for j in range(i):
            if c >> TR[i][j] & 1: r[i] |= 1 << j; r[j] |= 1 << i
    return r
def regular(r, n):
    for s, M in SUB[n]:
        d = (r[s[0]] & M).bit_count()
        if OK(len(s), d) and all((r[v] & M).bit_count() == d for v in s): return s
def canon(r, n):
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
def ext(x):
    a, n = x; R = []
    for m in range(1 << n):
        r = rows_of(a | m << n * (n - 1) // 2, n + 1); s = regular(r, n + 1)
        R.append((None, list(s) + [v for v in range(n + 1) if v not in s], len(s)) if s else canon(r, n + 1))
    return R
def can9(c): return canon(rows_of(c, 9), 9)
def code(s): b = ''.join(format(ord(x) - 63, '06b') for x in s[1:]); return sum(int(b[k]) << k for k in range(36))
def main():
    W = [code(s.strip()) for s in open(wins)]; t0 = time.time(); key = {}; tab = {1: [0]}; hints = {}; used = set(); assert len(W) < 65520
    with Pool(3) as P:
        for i, (k, o) in enumerate(P.map(can9, W, 64)): assert k not in key; key[k] = (i, o)
        for n in range(1, 9):
            nxt = {}; hs = []
            for R in P.imap(ext, [(a, n) for a in tab[n]], 8):
                H = 0
                for m, x in enumerate(R):
                    if x[0] is None: o, idx = x[1], (32752 if n < 8 else 65520) + x[2]
                    elif n < 8: k, o = x; idx = nxt.setdefault(k, len(nxt))
                    else:
                        idx, w = key[x[0]]; used.add(idx); o = [0] * 9          # window idx relabelled by w = this graph relabelled by its order
                        for y in range(9): o[w[y]] = x[1][y]
                    H |= (idx | sum(v << 3 * y for y, v in enumerate(o)) << 16) << 40 * m if n < 8 else (idx | sum(v << 4 * y for y, v in enumerate(o)) << 17) << 56 * m
                hs.append(H)
            hints[n] = hs; tab[n + 1] = list(nxt)
    n8 = len(tab[8]); print('classes', [len(tab[n]) for n in range(1, 9)], len(W), 'windows, reached', len(used), f'{time.time() - t0:.0f} s'); assert len(used) == len(W) and n8 < 32752
    if '--count' in sys.argv: return
    w = lambda name, s: open(f'{out}/{name}.lean', 'w').write(s); head = f'\n/-! Written by `gen/small9.py {fam}`. -/\n\nnamespace {NSP}\n\n'; end = f'\nend {NSP}\n'; opt = 'set_option maxRecDepth 100000\n\n'
    lst = lambda xs: '[' + ',\n  '.join(map(hex, xs)) + ']\n'
    w(f'{NAME}Cls', head[1:] + f'/-- Size and degree of a regular set that must not occur. -/\ndef allow (m d : Nat) : Bool := {LEANOK}\n\n' + ''.join(f'def cls{n} : Nat := {hex(sum(c << 28 * i for i, c in enumerate(tab[n])))}\n' for n in range(1, 9))
      + 'def cls9 : Nat := ' + hex(sum(c << 36 * i for i, c in enumerate(W))) + '\n' + ''.join(f'def hints{n} : List Nat := ' + lst(hints[n]) for n in range(1, 8)) + end)
    NC = max(1, n8 // 100); cov = []; B = -(-n8 // NC); B += B % 2; NC = -(-n8 // B)
    for k in range(NC):
        lo, hi = k * B, min(n8, (k + 1) * B); w(f'{NAME}Hints{k}', head[1:] + f'def hintsB{k} : List Nat := ' + lst(hints[8][lo:hi]) + end)
        s = f'import N113.NineCov\nimport N113.{NAME}Cls\nimport N113.{NAME}Hints{k}\n' + head + opt
        for a in range(lo, hi, 2): z = min(2, hi - a); cov.append((a, z)); s += f'theorem cov_{a} : Nine.okClasses9 allow false cls8 cls9 {len(W)} 8 {a} ((hintsB{k}.drop {a - lo}).take {z}) = true := by decide +kernel\n'
        w(f'{NAME}Cov{k}', s + end)
    NW = max(1, len(W) // 480); step = -(-len(W) // NW); step += -step % 4; NW = -(-len(W) // step); win = []
    for k in range(NW):
        s = f'import N113.{NAME}Check\n' + head + opt
        for a in range(k * step, min(len(W), (k + 1) * step), 4): z = min(4, len(W) - a); win.append((a, z)); s += f'theorem win_{a} : checkFrom {a} {z} = true := by decide +kernel\n'
        w(f'{NAME}Win{k:02d}', s + end)
    src = open('N113/In17Check.lean').read(); new = src.replace('In17Tab', f'{NAME}Tab').replace('In17Cls', f'{NAME}Cls').replace('nine17.py', 'small9.py').replace('N113.In17', NSP).replace('Nine.check', f'{SC}.check'); assert 'In17' not in new
    w(f'{NAME}Check', new)
    s = f'import N113.{NAME}Check\nimport N113.SmallLogic\n' + ''.join(f'import N113.{NAME}Cov{k}\n' for k in range(NC)) + ''.join(f'import N113.{NAME}Win{k:02d}\n' for k in range(NW)) + head + 'open Finset RegularCert\nopen N46 (HoldsN)\n\n' + opt
    big = {}          # orders with more than 16 classes: pieces of 8 classes (one proof for all 320 classes on seven vertices of eq44 needed more than 6 GB)
    for n in range(1, 8):
        c, T = len(tab[n]), f'cls{n} cls{n + 1} {len(tab[n + 1])} {n}'
        if c <= 16: s += f'theorem small{n} : okClasses allow false {T} 0 hints{n} = true := by decide +kernel\n'; continue
        P = [(a, min(8, c - a)) for a in range(0, c, 8)]; big[n] = c
        for a, z in P: s += f'theorem sm{n}_{a} : okClasses allow false {T} {a} ((hints{n}.drop {a}).take {z}) = true := by decide +kernel\n'
        s += f'theorem s{n}c0 : ∀ i < 0, Settled allow false {T} i := fun i h => absurd h (Nat.not_lt_zero i)\n'
        for a, z in P: s += f'theorem s{n}c{a + z} : ∀ i < {a + z}, Settled allow false {T} i := below s{n}c{a} (okClasses_spec sm{n}_{a})\n'
    s += f'\ntheorem c0 : ∀ i < 0, Nine.Settled9 allow false cls8 cls9 {len(W)} 8 i := fun i h => absurd h (Nat.not_lt_zero i)\n'
    for a, z in cov: s += f'theorem c{a + z} : ∀ i < {a + z}, Nine.Settled9 allow false cls8 cls9 {len(W)} 8 i := below c{a} (Nine.okClasses9_spec cov_{a})\n'
    s += f'\ntheorem w0 : ∀ i < 0, {SC}.check labels vecs (Nine.entry9 cls9 i) = true := fun i h => absurd h (Nat.not_lt_zero i)\n'
    for a, z in win: s += f'theorem w{a + z} : ∀ i < {a + z}, {SC}.check labels vecs (Nine.entry9 cls9 i) = true := below w{a} (checkFrom_spec win_{a})\n'
    s += f'''
theorem cov9 {{V : Type*}} (G : SimpleGraph V) : Nine.Cov9 allow false G 9 cls9 {len(W)} := by
  have co : false = true → Bad allow Gᶜ → Bad allow G := fun h => absurd h (by simp)
  have all : ∀ {{T0 T cnt n c : ℕ}} {{l : List ℕ}}, okClasses allow false T0 T cnt n 0 l = true → l.length = c → ∀ i < c, Settled allow false T0 T cnt n i :=
    fun h e i hi => okClasses_spec h i (Nat.zero_le _) (by omega)
  have s1 : Cov allow false G 1 cls1 1 := Cov.one G (by decide +kernel)
''' + ''.join(f'  have s{n + 1} := s{n}.step co (by norm_num) ' + (f's{n}c{big[n]}' if n in big else f'(all small{n} (by decide +kernel))') + '\n' for n in range(1, 8)) + f'''  exact Nine.step9 co (by norm_num) s8 c{n8}

theorem bad (H : SimpleGraph (Fin {HOST})) : Bad allow H := by
  obtain ⟨U, hU, pos⟩ := {SC}.exists_window labels vecs H
  have cU := (mem_powersetCard.1 hU).2
  let e : Fin 9 → Fin {HOST} := fun i => U.orderEmbOfFin cU i
  have ran : ∀ v, (∃ x, e x = v) ↔ v ∈ U := fun v => by
    have := U.range_orderEmbOfFin cU
    rw [← mem_coe, ← this]; rfl
  rcases cov9 H e (U.orderEmbOfFin cU).injective with r | ⟨i, hi, e', inj, h1, -, h2⟩ | ⟨h, -⟩
  · exact r
  · have img : univ.image e' = U := by
      ext v; rw [← ran v, ← h1 v]; simp
    have := {SC}.score_neg good inj h2 (w{len(W)} i hi)
    rw [img] at this
    exact absurd pos (not_le.2 this)
  · exact absurd h (by simp)

/-- **Every graph on {HOST} vertices has a clique of {r_} vertices, an independent set of {s_} vertices or a regular induced subgraph on {"at least" if REG == "HasRegGE" else "exactly"} six vertices.** -/
theorem upper (H : SimpleGraph (Fin {HOST})) : ¬ H.CliqueFree {r_} ∨ ¬ H.IndepSetFree {s_} ∨ {REG} H 6 := by
  obtain ⟨S, d, a, r⟩ := bad H
  exact Small.{fam} S d a (fun v hv => by convert r v hv)

end {NSP}

#print axioms {NSP}.upper
'''
    w(f'{NAME}Main', s)
if __name__ == '__main__': main()
