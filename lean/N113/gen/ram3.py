#!/usr/bin/env python3
"""ram3.py OUT.lean -- ge6(3,3) = eq6(3,3) = 6 and ge6(3,4) = eq6(3,4) = 9 by complete lists. At these orders (R(3,3), R(3,4)) every graph has a triangle or an independent s-set, so one upper
bound serves both; the graph of the order below has no regular induced subgraph on six or more vertices either. Uses rows_of and canon of small9.py. Run from gluing/lean."""
import sys
from itertools import combinations
out = sys.argv[1]; sys.argv = ['small9.py', 'ge35', '', '']; sys.path.insert(0, 'N113/gen')
import small9 as S

def case(s, N, g6):
    ok = lambda m, d: m == 3 and d == 2 or m == s and d == 0
    X = f'R3{s}'; tab = {1: [0]}; hints = {}
    def bad_set(r, Q):
        for q, M in Q:
            d = (r[q[0]] & M).bit_count()
            if ok(len(q), d) and all((r[v] & M).bit_count() == d for v in q): return q
    for n in range(1, N):
        nxt = {}; hs = []; wide = n == 8
        Q = [(q, sum(1 << v for v in q)) for m in sorted({3, s}) for q in combinations(range(n + 1), m)]
        for a in tab[n]:
            H = 0
            for m in range(1 << n):
                r = S.rows_of(a | m << n * (n - 1) // 2, n + 1); bad = bad_set(r, Q)
                if bad: o = list(bad) + [v for v in range(n + 1) if v not in bad]; idx = (65520 if wide else 32752) + len(bad)
                else: k, o = S.canon(r, n + 1); idx = nxt.setdefault(k, len(nxt))
                H |= (idx | sum(v << 4 * y for y, v in enumerate(o)) << 17) << 56 * m if wide else (idx | sum(v << 3 * y for y, v in enumerate(o)) << 16) << 40 * m
            hs.append(H)
        hints[n] = hs; tab[n + 1] = list(nxt)
    assert not tab[N]; print(f'(3,{s}): classes', [len(tab[n]) for n in range(1, N + 1)])
    b = ''.join(format(ord(c) - 63, '06b') for c in g6[1:]); n = ord(g6[0]) - 63; assert n == N - 1; k = R = 0
    for j in range(1, n):
        for i in range(j): R |= int(b[k]) * (1 << n * i + j | 1 << n * j + i); k += 1
    top = min(N, 8)
    t = f'\nnamespace {X}\n\n/-- A triangle or an independent set of {s} vertices. -/\ndef allow (m d : Nat) : Bool := (Nat.beq m 3 && Nat.beq d 2) || (Nat.beq m {s} && Nat.beq d 0)\n\n'
    t += ''.join(f'def cls{i} : Nat := {hex(sum(c << 28 * j for j, c in enumerate(tab[i])))}\n' for i in range(1, top + 1))
    t += ''.join(f'def hints{i} : List Nat := [' + ',\n  '.join(map(hex, hints[i])) + ']\n' for i in range(1, N))
    t += '\n' + ''.join(f'theorem small{i} : okClasses allow false cls{i} cls{i + 1} {len(tab[i + 1])} {i} 0 hints{i} = true := by decide +kernel\n' for i in range(1, top))
    if N == 9: t += f'theorem last : Nine.okClasses9 allow false cls8 0 0 8 0 hints8 = true := by decide +kernel\ntheorem len8 : hints8.length = {len(tab[8])} := by decide +kernel\n'
    t += f'''
theorem bad (G : SimpleGraph (Fin {N})) : Bad allow G := by
  have co : false = true → Bad allow Gᶜ → Bad allow G := fun h => absurd h (by simp)
  have all : ∀ {{T0 T cnt n c : ℕ}} {{l : List ℕ}}, okClasses allow false T0 T cnt n 0 l = true → l.length = c → ∀ i < c, Settled allow false T0 T cnt n i :=
    fun h e i hi => okClasses_spec h i (Nat.zero_le _) (by omega)
  have s1 : Cov allow false G 1 cls1 1 := Cov.one G (by decide +kernel)
''' + ''.join(f'  have s{i + 1} := s{i}.step co (by norm_num) (all small{i} (by decide +kernel))\n' for i in range(1, top))
    if N == 9: t += '  have s9 := Nine.step9 co (by norm_num) s8 (fun i hi => Nine.okClasses9_spec last i (Nat.zero_le _) (by rw [len8]; omega))\n'
    t += f'''  rcases s{N} id Function.injective_id with r | ⟨i, hi, -⟩ | ⟨h, -⟩
  · exact r
  · exact absurd hi (Nat.not_lt_zero i)
  · exact absurd h (by simp)

theorem upper (G : SimpleGraph (Fin {N})) : ¬ G.CliqueFree 3 ∨ ¬ G.IndepSetFree {s} := by
  obtain ⟨S, d, a, r⟩ := bad G
  rw [allow, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at a
  rcases a with ⟨a, b⟩ | ⟨a, b⟩
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inl (Small.clique (Nat.eq_of_beq_eq_true a) (fun v hv => by convert r v hv))
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inr (Small.indep (Nat.eq_of_beq_eq_true a) (fun v hv => by convert r v hv))

/-- The sets that the lower-bound graph must not have. -/
def allowL (m d : Nat) : Bool := allow m d || Nat.ble 6 m

def R : Nat := {R}

def low : SimpleGraph (Fin {n}) where
  Adj x y := R.testBit ({n} * x + y) = true
  symm := by
    have : ∀ x y : Fin {n}, R.testBit ({n} * x + y) = true → R.testBit ({n} * y + x) = true := by decide +kernel
    exact fun x y h => this x y h
  loopless := ⟨by
    have : ∀ x : Fin {n}, ¬ R.testBit ({n} * x + x) = true := by decide +kernel
    exact this⟩

theorem all_sets : SmallLower.okBlocks allowL {n} R 1 = true := by decide +kernel

open scoped Classical in
theorem lower : low.CliqueFree 3 ∧ low.IndepSetFree {s} ∧ ¬ HasRegGE low 6 := by
  have no : ∀ {{S : Finset (Fin {n})}}, S.Nonempty → ∀ {{d : ℕ}}, (∀ v ∈ S, (S.filter (low.Adj v)).card = d) → allowL S.card d = false :=
    fun ne _ reg => SmallLower.no_bad (b := 1) low (fun _ _ => Iff.rfl) (by norm_num) (by norm_num) all_sets ne reg
  refine ⟨?_, ?_, fun h => ?_⟩
  · by_contra h
    obtain ⟨S, c, hd⟩ := SmallLower.of_clique (r := 2) h
    have a := no (S := S) (card_pos.1 (by omega)) (d := 2) (fun v hv => by convert hd v hv)
    simp [allowL, allow, c] at a
  · by_contra h
    obtain ⟨S, c, hd⟩ := SmallLower.of_indep h
    have a := no (S := S) (card_pos.1 (by omega)) (d := 0) (fun v hv => by convert hd v hv)
    simp [allowL, allow, c] at a
  · obtain ⟨S, c, d, hd⟩ := h
    have a := no (S := S) (card_pos.1 (by omega)) (d := d) (fun v hv => by convert hd v hv)
    have a2 := (Bool.or_eq_false_iff.1 a).2
    rw [Nat.ble_eq_true_of_le c] at a2
    exact absurd a2 (by simp)

end {X}
'''
    for q, reg, w in (('ge', 'HasRegGE', 'at least'), ('eq', 'HasReg', 'exactly')):
        no = f'{X}.lower.2.2' if q == 'ge' else f'fun ⟨S, c, r⟩ => {X}.lower.2.2 ⟨S, c.ge, r⟩'
        t += f'''
/-- **{q}6(3,{s}) = {N}**: every graph on at least {N} vertices has a triangle, an independent set of {s} vertices or a regular induced subgraph on {w} six vertices, and some graph on {n}
vertices has none of them. -/
theorem {q}3{s}_eq_{N} :
    (∀ m ≥ {N}, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 3 ∨ ¬ G.IndepSetFree {s} ∨ {reg} G 6) ∧
      ∃ G : SimpleGraph (Fin {n}), G.CliqueFree 3 ∧ G.IndepSetFree {s} ∧ ¬ {reg} G 6 :=
  ⟨fun _ hm G => SmallUp.up_{reg} (Fin.castLEEmb hm) G (({X}.upper _).imp id .inl), {X}.low, {X}.lower.1, {X}.lower.2.1, {no}⟩

#print axioms {q}3{s}_eq_{N}
'''
    return t

if __name__ == '__main__':
    body = case(3, 6, 'DqK') + case(4, 9, 'G`_gqK')
    with open(out, 'w') as f:
        f.write('import N113.NineCov\nimport N113.SmallLogic\nimport N113.SmallLower\nimport N113.SmallUp\n\n/-! ge6 and eq6 for (3,3) and (3,4) by complete lists; written by `gen/ram3.py`. -/\n\n'
                'namespace N113\n\nopen Finset RegularCert\n\nset_option maxRecDepth 100000\n' + body + '\nend N113\n')
