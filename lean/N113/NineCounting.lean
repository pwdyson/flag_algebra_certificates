import N113.SetScore

/-!
# Windows on nine vertices: squares with `k` labelled roots and tails of `l`, `k + 2 l = 9`

The statements of `Counting.lean` and `SetScore.lean` for windows of nine vertices (the scores themselves are the same).
-/

namespace N113.Nine

open Finset

variable {V ι : Type*} [DecidableEq V] [Fintype ι]

theorem wt_mul_card [Fintype V] {N k l : ℕ} {w : ℕ → ℤ} {L : ℤ} (h : Fintype.card V = N) (hN : 9 ≤ N) (kl : k + 2 * l = 9)
    (hw : ∀ j ≤ l, w j * ((N - 9 + j).choose j : ℤ) = L) {R P Q : Finset V} (hR : R.card = k) (hP : P.card = l)
    (hQ : Q.card = l) (dP : Disjoint P R) (dQ : Disjoint Q R) :
    w (P ∩ Q).card * (((univ.powersetCard 9).filter fun U => R ∪ (P ∪ Q) ⊆ U).card : ℤ) = L := by
  have u : (P ∪ Q).card + (P ∩ Q).card = 2 * l := by rw [card_union_add_card_inter, hP, hQ]; ring
  have t : (R ∪ (P ∪ Q)).card = k + (P ∪ Q).card := by
    rw [card_union_of_disjoint (disjoint_union_right.2 ⟨dP.symm, dQ.symm⟩), hR]
  have i : (P ∩ Q).card ≤ l := hP ▸ card_le_card inter_subset_left
  rw [card_supersets _ _ (by omega), h, t, ← hw _ i]
  congr 3 <;> omega

/-- **The scores of all windows add up to a sum of squares.** -/
theorem sum_score [Fintype V] {N k l : ℕ} {w : ℕ → ℤ} {L : ℤ} (h : Fintype.card V = N) (hN : 9 ≤ N) (kl : k + 2 * l = 9)
    (hw : ∀ j ≤ l, w j * ((N - 9 + j).choose j : ℤ) = L) (F : (Fin k → V) → Finset V → ι → ℤ) :
    ∑ U ∈ univ.powersetCard 9, score l w F U =
      L * ∑ f ∈ (univ : Finset (Fin k → V)).filter fun f => Function.Injective f,
        ∑ i, (∑ P ∈ (univ \ rts f).powersetCard l, F f P i) ^ 2 := by
  classical
  have inner : ∀ U ∈ (univ : Finset V).powersetCard 9, score l w F U =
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
  have swap : ∀ P ∈ (univ \ rts f).powersetCard l, ∑ U ∈ (univ : Finset V).powersetCard 9,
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

theorem sum_score_nonneg [Fintype V] {N k l : ℕ} {w : ℕ → ℤ} {L : ℤ} (h : Fintype.card V = N) (hN : 9 ≤ N) (kl : k + 2 * l = 9)
    (hL : 0 ≤ L) (hw : ∀ j ≤ l, w j * ((N - 9 + j).choose j : ℤ) = L) (F : (Fin k → V) → Finset V → ι → ℤ) :
    0 ≤ ∑ U ∈ univ.powersetCard 9, score l w F U := by
  rw [sum_score h hN kl hw]; positivity

/-! ## Caps -/

/-- The cap score of a window: a vertex `v` is left out, `W (U - v) S` is the weight of a `c`-set `S` of the other seven. -/
def capScore (c : ℕ) (W : Finset V → Finset V → ℤ) (P : Finset V → Finset V) (B M : ℤ) (U : Finset V) : ℤ :=
  ∑ v ∈ U, ∑ S ∈ (U.erase v).powersetCard c,
    W (U.erase v) S * (B - (P S ∩ U.erase v).card - M * if v ∈ P S then 1 else 0)


theorem sum_sc_nonneg [Fintype V] {N k l : ℕ} {w : ℕ → ℤ} {L : ℤ} (h : Fintype.card V = N) (hN : 9 ≤ N) (kl : k + 2 * l = 9)
    (hL : 0 ≤ L) (hw : ∀ j ≤ l, w j * ((N - 9 + j).choose j : ℤ) = L) (F : Finset V → Finset V → ι → ℤ) :
    0 ≤ ∑ U ∈ (univ : Finset V).powersetCard 9, sc k l w F U := by
  have s := sum_score_nonneg h hN kl hL hw (fun f : Fin k → V => F (rts f))
  simp only [score_sets, ← mul_sum] at s
  exact nonneg_of_mul_nonneg_right s (by exact_mod_cast k.factorial_pos)

end N113.Nine
