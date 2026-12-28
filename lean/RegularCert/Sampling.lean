import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# The sampling identity behind a square term

For `f` on the `k`-subsets of an `N`-set `X`, an ordered sample `u` from `X`, and index sets `A`, `B j` of size `k` with
`|A ∩ B j| = j`,

  `C(N,k) * ∑ u, f (u A) * ∑ j ≤ k, C(k,j) C(N-k,k-j) f (u (B j)) = (number of samples) * (∑ S, f S) ^ 2`.

In particular the left-hand sum is nonnegative.
-/

namespace RegularCert

open Finset
open scoped Classical

variable {ι X : Type*} [Fintype ι] [Fintype X]

/-- The pairs of `k`-subsets of `X` that meet in `j` elements. -/
noncomputable def pairs (X : Type*) [Fintype X] (k j : ℕ) : Finset (Finset X × Finset X) :=
  (powersetCard k univ ×ˢ powersetCard k univ).filter fun p => (p.1 ∩ p.2).card = j

theorem mem_pairs {k j : ℕ} {p : Finset X × Finset X} :
    p ∈ pairs X k j ↔ p.1.card = k ∧ p.2.card = k ∧ (p.1 ∩ p.2).card = j := by
  simp [pairs, mem_powersetCard, and_assoc]

/-- The number of `k`-sets that meet a given `k`-set in `j` elements. -/
theorem card_meet (S : Finset X) (k j : ℕ) (hj : j ≤ k) :
    ((powersetCard k (univ : Finset X)).filter fun T => (S ∩ T).card = j).card =
      S.card.choose j * (Fintype.card X - S.card).choose (k - j) := by
  rw [← card_powersetCard j S, ← card_compl, ← card_powersetCard (k - j) Sᶜ, ← card_product]
  refine card_nbij' (fun T => (S ∩ T, T \ S)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hT
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    have := card_sdiff_add_card_inter T S
    rw [inter_comm] at this
    refine ⟨⟨inter_subset_left, hT.2⟩, ?_, by omega⟩
    intro x hx; simp only [mem_sdiff] at hx; simpa using hx.2
  · rintro ⟨a, b⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨ha, ca⟩, hb, cb⟩ := h
    have d : Disjoint a b := disjoint_left.2 fun x hx hy => (mem_compl.1 (hb hy)) (ha hx)
    have e : S ∩ (a ∪ b) = a := by
      ext x; simp only [mem_inter, mem_union]
      exact ⟨fun ⟨s, h⟩ => h.resolve_right fun hy => mem_compl.1 (hb hy) s, fun h => ⟨ha h, .inl h⟩⟩
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq]
    exact ⟨by rw [card_union_of_disjoint d]; omega, by rw [e, ca]⟩
  · intro T _
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · rintro ⟨a, b⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨ha, -⟩, hb, -⟩ := h
    ext x
    · simp only [mem_inter, mem_union]
      exact ⟨fun ⟨s, h⟩ => h.resolve_right fun hy => mem_compl.1 (hb hy) s, fun h => ⟨ha h, .inl h⟩⟩
    · simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨h, s⟩ => h.resolve_left fun hy => s (ha hy), fun h => ⟨.inr h, mem_compl.1 (hb h)⟩⟩

theorem card_pairs (k j : ℕ) (hj : j ≤ k) :
    (pairs X k j).card =
      (Fintype.card X).choose k * (k.choose j * (Fintype.card X - k).choose (k - j)) := by
  have : (pairs X k j).card = ∑ S ∈ powersetCard k (univ : Finset X),
      ((powersetCard k (univ : Finset X)).filter fun T => (S ∩ T).card = j).card := by
    simp only [pairs, card_filter, sum_product]
  rw [this, sum_congr rfl fun S hS => by rw [card_meet S k j hj, (mem_powersetCard.1 hS).2], sum_const,
    card_powersetCard, card_univ, smul_eq_mul]

/-- Two colourings with colour classes of the same sizes differ by a permutation. -/
theorem exists_perm {C : Type*} (c d : X → C)
    (h : ∀ a, (univ.filter fun x => c x = a).card = (univ.filter fun x => d x = a).card) :
    ∃ π : Equiv.Perm X, ∀ x, d (π x) = c x := by
  have e : ∀ a, Nonempty ({x // c x = a} ≃ {x // d x = a}) := fun a =>
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h a])⟩
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight fun a => (e a).some).trans (Equiv.sigmaFiberEquiv d)), fun x => ?_⟩
  exact ((e (c x)).some ⟨x, rfl⟩).2

/-- Two pairs of `k`-sets that meet in the same number of elements differ by a permutation. -/
theorem exists_perm_pairs {k j : ℕ} {p q : Finset X × Finset X} (hp : p ∈ pairs X k j)
    (hq : q ∈ pairs X k j) :
    ∃ π : Equiv.Perm X, p.1.map π.toEmbedding = q.1 ∧ p.2.map π.toEmbedding = q.2 := by
  have key : ∀ r ∈ pairs X k j, ∀ a b : Bool,
      (univ.filter fun x => (decide (x ∈ r.1), decide (x ∈ r.2)) = (a, b)).card =
        match a, b with
        | true, true => j
        | true, false => k - j
        | false, true => k - j
        | false, false => Fintype.card X - (k + k - j) := by
    intro r hr a b
    obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hr
    have i1 := card_sdiff_add_card_inter r.1 r.2
    have i2 := card_sdiff_add_card_inter r.2 r.1
    have i3 := card_union_add_card_inter r.1 r.2
    rw [inter_comm] at i2
    cases a <;> cases b <;> simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
    · rw [show (univ.filter fun x => x ∉ r.1 ∧ x ∉ r.2) = (r.1 ∪ r.2)ᶜ by ext; simp, card_compl]
      omega
    · rw [show (univ.filter fun x => x ∉ r.1 ∧ x ∈ r.2) = r.2 \ r.1 by ext; simp [and_comm]]
      omega
    · rw [show (univ.filter fun x => x ∈ r.1 ∧ x ∉ r.2) = r.1 \ r.2 by ext; simp]
      omega
    · rw [show (univ.filter fun x => x ∈ r.1 ∧ x ∈ r.2) = r.1 ∩ r.2 by ext; simp]
      omega
  obtain ⟨π, hπ⟩ := exists_perm (fun x => (decide (x ∈ p.1), decide (x ∈ p.2)))
    (fun x => (decide (x ∈ q.1), decide (x ∈ q.2)))
    (fun ⟨a, b⟩ => by
      have e := (key p hp a b).trans (key q hq a b).symm
      convert e)
  have h1 : ∀ x, π x ∈ q.1 ↔ x ∈ p.1 := fun x => by simpa using congrArg Prod.fst (hπ x)
  have h2 : ∀ x, π x ∈ q.2 ↔ x ∈ p.2 := fun x => by simpa using congrArg Prod.snd (hπ x)
  refine ⟨π, ?_, ?_⟩
  · ext y
    rw [← π.apply_symm_apply y, h1]; simp
  · ext y
    rw [← π.apply_symm_apply y, h2]; simp

/-- For index sets `A`, `B` of size `k` that meet in `j` elements, the pair `(u A, u B)` is equally often each pair
of `k`-sets that meet in `j` elements. -/
theorem sum_embedding {k j : ℕ} (A B : Finset ι) (hA : A.card = k) (hB : B.card = k)
    (hAB : (A ∩ B).card = j) (F : Finset X × Finset X → ℤ) :
    ((pairs X k j).card : ℤ) * ∑ u : ι ↪ X, F (A.map u, B.map u) =
      Fintype.card (ι ↪ X) * ∑ p ∈ pairs X k j, F p := by
  let c : Finset X × Finset X → ℤ := fun p => ((univ.filter fun u : ι ↪ X => (A.map u, B.map u) = p).card : ℤ)
  have mem : ∀ u : ι ↪ X, (A.map u, B.map u) ∈ pairs X k j := fun u => by
    rw [mem_pairs]; simp only [card_map, ← map_inter]; exact ⟨hA, hB, hAB⟩
  have hc : ∀ p ∈ pairs X k j, ∀ q ∈ pairs X k j, c p = c q := by
    intro p hp q hq
    obtain ⟨π, h1, h2⟩ := exists_perm_pairs hp hq
    simp only [c, Nat.cast_inj]
    refine card_bij (fun u _ => u.trans π.toEmbedding) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      have a1 : A.map u = p.1 := congrArg Prod.fst hu
      have a2 : B.map u = p.2 := congrArg Prod.snd hu
      refine Prod.ext ?_ ?_
      · dsimp only; rw [← map_map, a1, h1]
      · dsimp only; rw [← map_map, a2, h2]
    · intro u _ v _ h
      ext x; exact π.injective (DFunLike.congr_fun h x)
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      refine ⟨v.trans π.symm.toEmbedding, ?_, by ext x; simp⟩
      simp only [mem_filter, mem_univ, true_and]
      have a1 : A.map v = q.1 := congrArg Prod.fst hv
      have a2 : B.map v = q.2 := congrArg Prod.snd hv
      refine Prod.ext ?_ ?_
      · dsimp only; rw [← map_map, a1, ← h1]; ext x; simp
      · dsimp only; rw [← map_map, a2, ← h2]; ext x; simp
  have tot : ∀ H : Finset X × Finset X → ℤ,
      ∑ u : ι ↪ X, H (A.map u, B.map u) = ∑ p ∈ pairs X k j, c p * H p := by
    intro H
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := pairs X k j) (g := fun u : ι ↪ X => (A.map u, B.map u))
      (fun u _ => mem u)]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, nsmul_eq_mul]
  have one : (Fintype.card (ι ↪ X) : ℤ) = ∑ q ∈ pairs X k j, c q := by
    have := tot fun _ => 1
    simpa using this
  rw [tot F, one, ← nsmul_eq_mul, ← sum_const, sum_mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [Finset.sum_congr rfl fun p hp => by rw [hc p hp q hq]]

/-- **The sampling identity.** -/
theorem sampling_identity {k : ℕ} (A : Finset ι) (B : ℕ → Finset ι) (hA : A.card = k)
    (hB : ∀ j ≤ k, (B j).card = k) (hAB : ∀ j ≤ k, (A ∩ B j).card = j) (f : Finset X → ℤ) :
    ((Fintype.card X).choose k : ℤ) * ∑ u : ι ↪ X, f (A.map u) *
        ∑ j ∈ range (k + 1), (k.choose j * (Fintype.card X - k).choose (k - j) : ℕ) * f ((B j).map u) =
      Fintype.card (ι ↪ X) * (∑ S ∈ powersetCard k (univ : Finset X), f S) ^ 2 := by
  have step : ∀ j ∈ range (k + 1), ((pairs X k j).card : ℤ) * ∑ u : ι ↪ X, f (A.map u) * f ((B j).map u) =
      Fintype.card (ι ↪ X) * ∑ p ∈ pairs X k j, f p.1 * f p.2 := fun j hj => by
    have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    exact sum_embedding A (B j) hA (hB j hj') (hAB j hj') fun p => f p.1 * f p.2
  have all : (∑ S ∈ powersetCard k (univ : Finset X), f S) ^ 2 =
      ∑ j ∈ range (k + 1), ∑ p ∈ pairs X k j, f p.1 * f p.2 := by
    rw [sq, sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to (t := range (k + 1))
      (g := fun p : Finset X × Finset X => (p.1 ∩ p.2).card)]
    · rfl
    · intro p hp
      have := (mem_powersetCard.1 (mem_product.1 hp).1).2
      have := card_le_card (inter_subset_left (s₁ := p.1) (s₂ := p.2))
      simp only [mem_range]; omega
  have total := sum_congr rfl step
  rw [← mul_sum] at total
  rw [all, ← total]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => sum_congr rfl fun u _ => ?_
  rw [card_pairs k j (by simpa [Nat.lt_succ_iff] using hj)]
  push_cast; ring

/-- The sampled square is nonnegative. -/
theorem sampling_nonneg {k : ℕ} (A : Finset ι) (B : ℕ → Finset ι) (hA : A.card = k)
    (hB : ∀ j ≤ k, (B j).card = k) (hAB : ∀ j ≤ k, (A ∩ B j).card = j) (f : Finset X → ℤ) :
    0 ≤ ∑ u : ι ↪ X, f (A.map u) *
        ∑ j ∈ range (k + 1), (k.choose j * (Fintype.card X - k).choose (k - j) : ℕ) * f ((B j).map u) := by
  by_cases h : IsEmpty (ι ↪ X)
  · simp
  · obtain ⟨u⟩ := not_isEmpty_iff.1 h
    have le : k ≤ Fintype.card X := by
      rw [← hA, ← card_map u]; exact card_le_univ _
    have pos : (0 : ℤ) < (Fintype.card X).choose k := by exact_mod_cast Nat.choose_pos le
    refine nonneg_of_mul_nonneg_right ?_ pos
    rw [sampling_identity A B hA hB hAB f]
    positivity

end RegularCert
