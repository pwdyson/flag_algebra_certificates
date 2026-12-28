import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Windows on eight vertices, squares with four roots and tails of two

For a function `F R P` (a vector of integers) of a 4-set `R` and a 2-set `P` outside it, the window score of an 8-set `U` is
the sum over `R` in `U` and all ordered pairs of tails `P, Q` in `U` outside `R` of `wt P Q * (F R P · F R Q)`. The weight
makes up for the number of 8-sets that contain `R`, `P` and `Q`, so over all 8-sets of a set of 46 vertices the scores add
up to `780 * sum_R |sum_P F R P| ^ 2`, which is not negative.
-/

namespace N46

open Finset

variable {V ι : Type*} [DecidableEq V] [Fintype ι]

/-- `780 / C(38 + j, j)` for `j = |P ∩ Q|`. -/
def wt (P Q : Finset V) : ℤ := if (P ∩ Q).card = 0 then 780 else if (P ∩ Q).card = 1 then 20 else 1

/-- The dot product of the vectors of two tails. -/
def dot (F : Finset V → Finset V → ι → ℤ) (R P Q : Finset V) : ℤ := ∑ i, F R P i * F R Q i

/-- The score of a window `U`. -/
def score (F : Finset V → Finset V → ι → ℤ) (U : Finset V) : ℤ :=
  ∑ R ∈ U.powersetCard 4, ∑ P ∈ (U \ R).powersetCard 2, ∑ Q ∈ (U \ R).powersetCard 2, wt P Q * dot F R P Q

theorem card_supersets [Fintype V] (T : Finset V) (m : ℕ) (h : T.card ≤ m) :
    ((univ.powersetCard m).filter fun U => T ⊆ U).card = (Fintype.card V - T.card).choose (m - T.card) := by
  rw [← card_compl, ← card_powersetCard]
  refine card_nbij' (fun U => U \ T) (fun W => W ∪ T) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hU
    refine mem_coe.2 (mem_powersetCard.2 ?_)
    exact ⟨fun x hx => by simpa using (mem_sdiff.1 hx).2, by rw [card_sdiff_of_subset hU.2, hU.1]⟩
  · intro W hW
    replace hW := mem_powersetCard.1 (mem_coe.1 hW)
    have d : Disjoint W T := disjoint_left.2 fun x hx hy => (mem_compl.1 (hW.1 hx)) hy
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq]
    exact ⟨by rw [card_union_of_disjoint d, hW.2]; omega, subset_union_right⟩
  · intro U hU
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hU
    exact sdiff_union_of_subset hU.2
  · intro W hW
    replace hW := mem_powersetCard.1 (mem_coe.1 hW)
    have d : Disjoint W T := disjoint_left.2 fun x hx hy => (mem_compl.1 (hW.1 hx)) hy
    exact union_sdiff_cancel_right d

/-- The weight times the number of windows that contain `R`, `P`, `Q` is 780. -/
theorem wt_mul_card [Fintype V] (h : Fintype.card V = 46) {R P Q : Finset V} (hR : R.card = 4) (hP : P.card = 2)
    (hQ : Q.card = 2) (dP : Disjoint P R) (dQ : Disjoint Q R) :
    wt P Q * (((univ.powersetCard 8).filter fun U => R ∪ (P ∪ Q) ⊆ U).card : ℤ) = 780 := by
  have u : (P ∪ Q).card + (P ∩ Q).card = 4 := by rw [card_union_add_card_inter, hP, hQ]
  have t : (R ∪ (P ∪ Q)).card = 4 + (P ∪ Q).card := by
    rw [card_union_of_disjoint (disjoint_union_right.2 ⟨dP.symm, dQ.symm⟩), hR]
  have i : (P ∩ Q).card ≤ 2 := hP ▸ card_le_card inter_subset_left
  rw [card_supersets _ _ (by omega), h, t, show (P ∪ Q).card = 4 - (P ∩ Q).card by omega]
  unfold wt
  generalize (P ∩ Q).card = j at i
  interval_cases j <;> decide

/-- **The scores of all windows add up to a sum of squares.** -/
theorem sum_score [Fintype V] (h : Fintype.card V = 46) (F : Finset V → Finset V → ι → ℤ) :
    ∑ U ∈ univ.powersetCard 8, score F U =
      780 * ∑ R ∈ univ.powersetCard 4, ∑ i, (∑ P ∈ (univ \ R).powersetCard 2, F R P i) ^ 2 := by
  have inner : ∀ U ∈ (univ : Finset V).powersetCard 8, score F U =
      ∑ R ∈ univ.powersetCard 4, ∑ P ∈ (univ \ R).powersetCard 2, ∑ Q ∈ (univ \ R).powersetCard 2,
        if R ∪ (P ∪ Q) ⊆ U then wt P Q * dot F R P Q else 0 := by
    intro U _
    unfold score
    have tails : ∀ R : Finset V, (U \ R).powersetCard 2 = ((univ \ R).powersetCard 2).filter (· ⊆ U) := fun R => by
      ext P
      simp only [mem_powersetCard, mem_filter, subset_sdiff, subset_univ, true_and]
      tauto
    have rts : (U.powersetCard 4) = ((univ : Finset V).powersetCard 4).filter (· ⊆ U) := by
      ext R; simp only [mem_powersetCard, mem_filter, subset_univ, true_and]; tauto
    rw [rts, sum_filter]
    refine sum_congr rfl fun R _ => ?_
    rw [tails, sum_filter]
    split_ifs with hR
    · refine sum_congr rfl fun P _ => ?_
      rw [sum_filter]
      split_ifs with hP
      · refine sum_congr rfl fun Q _ => ?_
        simp only [union_subset_iff, hR, hP, true_and]
      · symm; exact sum_eq_zero fun Q _ => if_neg fun s => hP (union_subset_iff.1 (union_subset_iff.1 s).2).1
    · symm
      exact sum_eq_zero fun P _ => sum_eq_zero fun Q _ => if_neg fun s => hR (union_subset_iff.1 s).1
  rw [sum_congr rfl inner, sum_comm, mul_sum]
  refine sum_congr rfl fun R hR => ?_
  rw [sum_comm]
  have swap : ∀ P ∈ (univ \ R).powersetCard 2, ∑ U ∈ (univ : Finset V).powersetCard 8,
      ∑ Q ∈ (univ \ R).powersetCard 2, (if R ∪ (P ∪ Q) ⊆ U then wt P Q * dot F R P Q else 0) =
        ∑ Q ∈ (univ \ R).powersetCard 2, 780 * dot F R P Q := by
    intro P hP
    rw [sum_comm]
    refine sum_congr rfl fun Q hQ => ?_
    obtain ⟨sP, cP⟩ := mem_powersetCard.1 hP
    obtain ⟨sQ, cQ⟩ := mem_powersetCard.1 hQ
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (wt P Q),
      wt_mul_card h (mem_powersetCard.1 hR).2 cP cQ (subset_sdiff.1 sP).2 (subset_sdiff.1 sQ).2]
  rw [sum_congr rfl swap]
  simp only [← mul_sum]
  congr 1
  simp only [dot, sq, sum_mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun P _ => sum_comm

/-- So some window has a score that is not negative. -/
theorem exists_score_nonneg [Fintype V] (h : Fintype.card V = 46) (F : Finset V → Finset V → ι → ℤ) :
    ∃ U : Finset V, U.card = 8 ∧ 0 ≤ score F U := by
  by_contra! neg
  have ne : ((univ : Finset V).powersetCard 8).Nonempty := powersetCard_nonempty.2 (by rw [card_univ, h]; norm_num)
  have lt := sum_neg (fun U hU => neg U (mem_powersetCard.1 hU).2) ne
  rw [sum_score h] at lt
  exact absurd lt (not_lt.2 (by positivity))

end N46
