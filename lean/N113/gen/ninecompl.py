#!/usr/bin/env python3
"""ninecompl.py OUT.lean -- writes N113/NineCompl.lean: one table for a graph and its complement (labels unchanged when all 21 pairs of a flag are flipped); rows are reversed by 11 exchanges."""
import sys
d = []; ok = []
for i in range(11):
    B = sum(65535 << 16 * t for t in range(2048) if not t >> i & 1)
    d += [f'def F{i} : Nat := 0x{B:x}', f'def fp{i} (t : Nat) : Nat := bif Nat.beq (Nat.land (Nat.shiftRight t {i}) 1) 0 then Nat.add t {1 << i} else Nat.sub t {1 << i}']
    ok.append(f'theorem fk{i} : okAll 0 F{i} {1 << i} fp{i} 2048 = true := by decide +kernel')
row = 'T'; pl = 't'
for i in range(11): row = f'(swp 0 F{i} {1 << i} {row})'
xs = ['t']
for i in range(10, -1, -1): xs.append(f'(fp{i} {xs[-1]})')
have = ''; prev = 'h'
for m, i in enumerate(range(10, -1, -1)): have += f'  have h{m} := (okAll_spec fk{i} {xs[m]} {prev}).1\n'; prev = f'h{m}'
rw = ''; prev = 'h'
for m, i in enumerate(range(10, -1, -1)): rw += f'  rw [swp_spec fk{i} _ {prev}]\n'; prev = f'h{m}'
open(sys.argv[1], 'w').write('''import N113.NineScore

/-!
# One table for a graph and its complement

If the label of a code does not change when all 21 pairs are flipped, `Fv` is the same for `G` and its complement: one check of a window serves both.
Written by `gen/ninecompl.py`.
-/

namespace N113.Nine

open Finset
open N46 (Tree force force_eq)

set_option maxRecDepth 100000

''' + '\n'.join(d) + '\n\n' + '\n'.join(ok) + f'''

/-- A row in reverse order. -/
def rowRev (T : Nat) : Nat := {row}

theorem rev_place : ∀ t < 2048, {xs[-1]} = 2047 - t := by decide +kernel

theorem rowRev_spec (T : ℕ) {{t : ℕ}} (h : t < 2048) : dg (rowRev T) t = dg T (2047 - t) := by
{have}  unfold rowRev
{rw}  rw [rev_place t h]
''' + '''
def revOk (tr : Tree) (r : Nat) : Bool := Nat.beq (rowRev (tr.get (Nat.sub 1023 r))) (tr.get r)

def revsOk (tr : Tree) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (Nat.add start n) (revOk tr) && revsOk tr start n

theorem revsOk_spec {tr : Tree} {s n : ℕ} (h : revsOk tr s n = true) : ∀ r, s ≤ r → r < s + n → revOk tr r = true := by
  induction n with
  | zero => intro r h1 h2; omega
  | succ n ih =>
    rw [revsOk, force_eq, Bool.and_eq_true] at h
    intro r h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show r < Nat.succ (s + n) from h2) with hr | rfl
    · exact ih h.2 r h1 hr
    · exact h.1

theorem label_compl {tr : Tree} (h : ∀ r < 1024, revOk tr r = true) {c d : ℕ} (e : c + d = 2 ^ 21 - 1) : labelN tr d = labelN tr c := by
  have r := Nat.eq_of_beq_eq_true (h (d % 1024) (Nat.mod_lt _ (by norm_num)))
  have e1 : Nat.sub 1023 (d % 1024) = c % 1024 := by change 1023 - d % 1024 = _; omega
  rw [e1] at r
  unfold labelN
  rw [← r, rowRev_spec _ (by omega), show 2047 - d / 1024 = c / 1024 by omega]

variable {V : Type*}

theorem code_compl (G : SimpleGraph V) {e : Fin 7 → V} (he : Function.Injective e) : code G e + code Gᶜ e = 2 ^ 21 - 1 := by
  classical
  unfold code
  rw [← sum_add_distrib, show (2 ^ 21 - 1 : ℕ) = ∑ j ∈ range 21, 2 ^ j by decide]
  refine sum_congr rfl fun j hj => ?_
  have ne : e (hi j) ≠ e (lo j) := he.ne (hi_ne_lo j (mem_range.1 hj))
  by_cases q : G.Adj (e (hi j)) (e (lo j)) <;> simp [SimpleGraph.compl_adj, q, ne]

theorem Fv_compl {lt vt : Tree} (h : ∀ r < 1024, revOk lt r = true) (G : SimpleGraph V) : Fv lt vt Gᶜ = Fv lt vt G := by
  classical
  funext R P i
  unfold Fv
  by_cases ex : ∃ e : Fin 7 → V, Lists e R P
  · rw [dif_pos ex, dif_pos ex, vecC, vecC, label_compl h (code_compl G ex.choose_spec.inj)]
  · rw [dif_neg ex, dif_neg ex]

end N113.Nine
''')
