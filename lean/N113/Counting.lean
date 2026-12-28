import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Windows on eight vertices: squares with `k` labelled roots and tails of `l`, `k + 2 l = 8`, and cap terms

`N46/Counting.lean` for any host size, any `k` and `l`, and roots in a fixed order (a map `f : Fin k → V`). Second part: the cap term. If
every set `S` that carries weight has at most `B` vertices in `P S`, the cap scores of all windows add up to something `>= 0`.
-/

namespace N113

open Finset

variable {V ι : Type*} [DecidableEq V] [Fintype ι]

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

/-- The root set of `f`. -/
def rts {k : ℕ} (f : Fin k → V) : Finset V := univ.image f

/-- The dot product of the vectors of two tails. -/
def dot {k : ℕ} (F : (Fin k → V) → Finset V → ι → ℤ) (f : Fin k → V) (P Q : Finset V) : ℤ := ∑ i, F f P i * F f Q i

open scoped Classical in
/-- The score of a window `U`: ordered roots `f` in `U`, ordered pairs of tails; the weight depends on the overlap of the tails. -/
noncomputable def score [Fintype V] {k : ℕ} (l : ℕ) (w : ℕ → ℤ) (F : (Fin k → V) → Finset V → ι → ℤ) (U : Finset V) : ℤ :=
  ∑ f ∈ (univ : Finset (Fin k → V)).filter fun f => Function.Injective f ∧ rts f ⊆ U,
    ∑ P ∈ (U \ rts f).powersetCard l, ∑ Q ∈ (U \ rts f).powersetCard l, w (P ∩ Q).card * dot F f P Q

/-- The weight times the number of windows that contain the roots, `P` and `Q` is `L`. -/
theorem wt_mul_card [Fintype V] {N k l : ℕ} {w : ℕ → ℤ} {L : ℤ} (h : Fintype.card V = N) (hN : 8 ≤ N) (kl : k + 2 * l = 8)
    (hw : ∀ j ≤ l, w j * ((N - 8 + j).choose j : ℤ) = L) {R P Q : Finset V} (hR : R.card = k) (hP : P.card = l)
    (hQ : Q.card = l) (dP : Disjoint P R) (dQ : Disjoint Q R) :
    w (P ∩ Q).card * (((univ.powersetCard 8).filter fun U => R ∪ (P ∪ Q) ⊆ U).card : ℤ) = L := by
  have u : (P ∪ Q).card + (P ∩ Q).card = 2 * l := by rw [card_union_add_card_inter, hP, hQ]; ring
  have t : (R ∪ (P ∪ Q)).card = k + (P ∪ Q).card := by
    rw [card_union_of_disjoint (disjoint_union_right.2 ⟨dP.symm, dQ.symm⟩), hR]
  have i : (P ∩ Q).card ≤ l := hP ▸ card_le_card inter_subset_left
  rw [card_supersets _ _ (by omega), h, t, ← hw _ i]
  congr 3 <;> omega

/-- **The scores of all windows add up to a sum of squares.** -/
theorem sum_score [Fintype V] {N k l : ℕ} {w : ℕ → ℤ} {L : ℤ} (h : Fintype.card V = N) (hN : 8 ≤ N) (kl : k + 2 * l = 8)
    (hw : ∀ j ≤ l, w j * ((N - 8 + j).choose j : ℤ) = L) (F : (Fin k → V) → Finset V → ι → ℤ) :
    ∑ U ∈ univ.powersetCard 8, score l w F U =
      L * ∑ f ∈ (univ : Finset (Fin k → V)).filter fun f => Function.Injective f,
        ∑ i, (∑ P ∈ (univ \ rts f).powersetCard l, F f P i) ^ 2 := by
  classical
  have inner : ∀ U ∈ (univ : Finset V).powersetCard 8, score l w F U =
      ∑ f ∈ (univ : Finset (Fin k → V)).filter fun f => Function.Injective f,
        ∑ P ∈ (univ \ rts f).powersetCard l, ∑ Q ∈ (univ \ rts f).powersetCard l,
          if rts f ∪ (P ∪ Q) ⊆ U then w (P ∩ Q).card * dot F f P Q else 0 := by
    intro U _
    unfold score
    have tails : ∀ R : Finset V, (U \ R).powersetCard l = ((univ \ R).powersetCard l).filter (· ⊆ U) := fun R => by
      ext P
      simp only [mem_powersetCard, mem_filter, subset_sdiff, subset_univ, true_and]
      tauto
    rw [← filter_filter, sum_filter]
    refine sum_congr rfl fun f _ => ?_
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
  refine sum_congr rfl fun f hf => ?_
  have cR : (rts f).card = k := by
    rw [rts, card_image_of_injective _ (mem_filter.1 hf).2, card_univ, Fintype.card_fin]
  rw [sum_comm]
  have swap : ∀ P ∈ (univ \ rts f).powersetCard l, ∑ U ∈ (univ : Finset V).powersetCard 8,
      ∑ Q ∈ (univ \ rts f).powersetCard l, (if rts f ∪ (P ∪ Q) ⊆ U then w (P ∩ Q).card * dot F f P Q else 0) =
        ∑ Q ∈ (univ \ rts f).powersetCard l, L * dot F f P Q := by
    intro P hP
    rw [sum_comm]
    refine sum_congr rfl fun Q hQ => ?_
    obtain ⟨sP, cP⟩ := mem_powersetCard.1 hP
    obtain ⟨sQ, cQ⟩ := mem_powersetCard.1 hQ
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (w (P ∩ Q).card),
      wt_mul_card h hN kl hw cR cP cQ (subset_sdiff.1 sP).2 (subset_sdiff.1 sQ).2]
  rw [sum_congr rfl swap]
  simp only [← mul_sum]
  congr 1
  simp only [dot, sq, sum_mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun P _ => sum_comm

theorem sum_score_nonneg [Fintype V] {N k l : ℕ} {w : ℕ → ℤ} {L : ℤ} (h : Fintype.card V = N) (hN : 8 ≤ N) (kl : k + 2 * l = 8)
    (hL : 0 ≤ L) (hw : ∀ j ≤ l, w j * ((N - 8 + j).choose j : ℤ) = L) (F : (Fin k → V) → Finset V → ι → ℤ) :
    0 ≤ ∑ U ∈ univ.powersetCard 8, score l w F U := by
  rw [sum_score h hN kl hw]; positivity

/-! ## Caps -/

/-- The cap score of a window: a vertex `v` is left out, `W (U - v) S` is the weight of a `c`-set `S` of the other seven. -/
def capScore (c : ℕ) (W : Finset V → Finset V → ℤ) (P : Finset V → Finset V) (B M : ℤ) (U : Finset V) : ℤ :=
  ∑ v ∈ U, ∑ S ∈ (U.erase v).powersetCard c,
    W (U.erase v) S * (B - (P S ∩ U.erase v).card - M * if v ∈ P S then 1 else 0)

/-- **The cap scores of all windows add up to a sum of terms `W * (N - 7) * (B - |P S|)`.** -/
theorem sum_capScore [Fintype V] {N : ℕ} (h : Fintype.card V = N) (hN : 7 ≤ N) (c : ℕ) (W : Finset V → Finset V → ℤ)
    (P : Finset V → Finset V) (B : ℤ) :
    ∑ U ∈ univ.powersetCard 8, capScore c W P B (N - 7) U =
      ∑ R ∈ univ.powersetCard 7, ∑ S ∈ R.powersetCard c, W R S * ((N - 7) * (B - (P S).card)) := by
  have move : ∑ U ∈ (univ : Finset V).powersetCard 8, capScore c W P B (N - 7) U =
      ∑ R ∈ (univ : Finset V).powersetCard 7, ∑ v ∈ univ \ R, ∑ S ∈ R.powersetCard c,
        W R S * (B - (P S ∩ R).card - (N - 7) * if v ∈ P S then 1 else 0) := by
    unfold capScore
    rw [sum_sigma' ((univ : Finset V).powersetCard 8), sum_sigma' ((univ : Finset V).powersetCard 7)]
    refine sum_nbij' (fun x => ⟨x.1.erase x.2, x.2⟩) (fun x => ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨U, v⟩ hx
      simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_sdiff, mem_univ] at hx ⊢
      exact ⟨by rw [card_erase_of_mem hx.2, hx.1], notMem_erase _ _⟩
    · rintro ⟨R, v⟩ hx
      simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_sdiff, mem_univ] at hx ⊢
      exact ⟨by rw [card_insert_of_notMem hx.2, hx.1], mem_insert_self _ _⟩
    · rintro ⟨U, v⟩ hx
      simp only [mem_sigma] at hx
      simp only [insert_erase hx.2]
    · rintro ⟨R, v⟩ hx
      simp only [mem_sigma, mem_sdiff, mem_univ, true_and] at hx
      simp only [erase_insert hx.2]
    · rintro ⟨U, v⟩ _; rfl
  rw [move]
  refine sum_congr rfl fun R hR => ?_
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have cR := (mem_powersetCard.1 hR).2
  have co : ((univ \ R).card : ℤ) = N - 7 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, h, cR]; omega
  have ind : (∑ v ∈ univ \ R, if v ∈ P S then (1 : ℤ) else 0) = ((P S).card : ℤ) - (P S ∩ R).card := by
    rw [sum_boole, show ((univ \ R).filter fun v => v ∈ P S) = P S \ R by ext; simp [and_comm]]
    have := card_sdiff_add_card_inter (P S) R
    push_cast [← this]; ring
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, co, ← mul_sum, ind]
  ring

theorem sum_capScore_nonneg [Fintype V] {N : ℕ} (h : Fintype.card V = N) (hN : 7 ≤ N) (c : ℕ) (W : Finset V → Finset V → ℤ)
    (P : Finset V → Finset V) (B : ℤ) (hW : ∀ R S, 0 ≤ W R S) (cap : ∀ R S, W R S ≠ 0 → ((P S).card : ℤ) ≤ B) :
    0 ≤ ∑ U ∈ univ.powersetCard 8, capScore c W P B (N - 7) U := by
  rw [sum_capScore h hN]
  refine sum_nonneg fun R _ => sum_nonneg fun S _ => ?_
  by_cases z : W R S = 0
  · simp [z]
  · have a := cap R S z
    have b : (0 : ℤ) ≤ (N : ℤ) - 7 := by omega
    exact mul_nonneg (hW R S) (mul_nonneg b (by omega))

end N113
