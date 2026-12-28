import N113.Counting

/-!
# Vectors that do not depend on the order of the roots

`sc k l w F U`: the score of a window with one term for each root *set* `R`. It is the score of `Counting.lean` divided by `k!`.
-/

namespace N113

open Finset

variable {V ι : Type*} [DecidableEq V] [Fintype ι]

noncomputable def sc (k l : ℕ) (w : ℕ → ℤ) (F : Finset V → Finset V → ι → ℤ) (U : Finset V) : ℤ :=
  ∑ R ∈ U.powersetCard k, ∑ P ∈ (U \ R).powersetCard l, ∑ Q ∈ (U \ R).powersetCard l, w (P ∩ Q).card * ∑ i, F R P i * F R Q i

theorem card_orders [Fintype V] {k : ℕ} {R : Finset V} (h : R.card = k) :
    ((univ : Finset (Fin k → V)).filter fun f => Function.Injective f ∧ rts f = R).card = k.factorial := by
  classical
  have e : Fintype.card (Fin k ≃ R) = k.factorial := by
    rw [Fintype.card_equiv (R.equivFinOfCardEq h).symm, Fintype.card_fin]
  rw [← e, ← card_univ]
  symm
  refine card_bij (fun q _ i => (q i : V)) ?_ ?_ ?_
  · intro q _
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun a b hab => q.injective (Subtype.ext hab), ?_⟩
    ext x
    simp only [rts, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (q i).2
    · intro hx; exact ⟨q.symm ⟨x, hx⟩, by simp⟩
  · intro q _ q' _ hq
    ext i; exact congrFun hq i
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    have mem : ∀ i, f i ∈ R := fun i => hf.2 ▸ mem_image_of_mem f (mem_univ i)
    let g : Fin k → R := fun i => ⟨f i, mem i⟩
    have inj : Function.Injective g := fun a b hab => hf.1 (congrArg Subtype.val hab)
    have bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2 ⟨inj, by simp [h]⟩
    exact ⟨Equiv.ofBijective g bij, mem_univ _, rfl⟩

theorem score_sets [Fintype V] (k l : ℕ) (w : ℕ → ℤ) (F : Finset V → Finset V → ι → ℤ) (U : Finset V) :
    score l w (fun f : Fin k → V => F (rts f)) U = k.factorial * sc k l w F U := by
  classical
  unfold score sc
  rw [mul_sum]
  have maps : ∀ f ∈ (univ : Finset (Fin k → V)).filter (fun f => Function.Injective f ∧ rts f ⊆ U), rts f ∈ U.powersetCard k := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    exact mem_powersetCard.2 ⟨hf.2, by rw [rts, card_image_of_injective _ hf.1, card_univ, Fintype.card_fin]⟩
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun R hR => ?_
  obtain ⟨sub, cR⟩ := mem_powersetCard.1 hR
  have fib : ((univ : Finset (Fin k → V)).filter (fun f => Function.Injective f ∧ rts f ⊆ U)).filter (fun f => rts f = R) =
      univ.filter fun f => Function.Injective f ∧ rts f = R := by
    ext f
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ sub⟩, h.2⟩⟩
  rw [fib]
  refine Eq.trans (sum_congr rfl (g := fun _ =>
    ∑ P ∈ (U \ R).powersetCard l, ∑ Q ∈ (U \ R).powersetCard l, w (P ∩ Q).card * ∑ i, F R P i * F R Q i) fun f hf => ?_)
    ((sum_const _).trans ?_)
  · rw [← (mem_filter.1 hf).2.2]; rfl
  · rw [card_orders cR, nsmul_eq_mul]

theorem sum_sc_nonneg [Fintype V] {N k l : ℕ} {w : ℕ → ℤ} {L : ℤ} (h : Fintype.card V = N) (hN : 8 ≤ N) (kl : k + 2 * l = 8)
    (hL : 0 ≤ L) (hw : ∀ j ≤ l, w j * ((N - 8 + j).choose j : ℤ) = L) (F : Finset V → Finset V → ι → ℤ) :
    0 ≤ ∑ U ∈ (univ : Finset V).powersetCard 8, sc k l w F U := by
  have s := sum_score_nonneg h hN kl hL hw (fun f : Fin k → V => F (rts f))
  simp only [score_sets, ← mul_sum] at s
  exact nonneg_of_mul_nonneg_right s (by exact_mod_cast k.factorial_pos)

end N113
