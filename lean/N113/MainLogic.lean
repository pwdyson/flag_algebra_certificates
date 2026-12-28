import N113.SetScore
import N113.Phi
import N113.Cap
import RegularCert.Defs

/-!
# The main certificate: squares in `G` and in its complement, and the cap of the triangles of both

The weight of a cap term is a function `g` of the invariant `Phi` of (seven vertices, triangle), so it needs no choice of an order.
-/

namespace N113

open Finset RegularCert

variable {V ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq V]

open scoped Classical in
/-- The weight of the triangle `S` in the 7-set `R`. -/
noncomputable def Wcap (g : ℕ → ℕ) (G : SimpleGraph V) (R S : Finset V) : ℤ := if G.IsNClique 3 S then (g (Phi G R S) : ℤ) else 0

/-- Squares on four and on six roots, and the cap term, of one graph. -/
noncomputable def side [Fintype V] (w : ℕ → ℤ) (F4 : SimpleGraph V → Finset V → Finset V → ι → ℤ) (F6 : SimpleGraph V → Finset V → Finset V → κ → ℤ)
    (g : ℕ → ℕ) (B M : ℤ) (G : SimpleGraph V) (U : Finset V) : ℤ :=
  sc 4 2 w (F4 G) U + sc 6 1 w (F6 G) U + capScore 3 (Wcap g G) (nonNbr G) B M U

theorem sum_side_nonneg [Fintype V] {N : ℕ} (h : Fintype.card V = N) (hN : 8 ≤ N) {w : ℕ → ℤ} {L : ℤ} (hL : 0 ≤ L)
    (hw : ∀ j ≤ 2, w j * ((N - 8 + j).choose j : ℤ) = L) (F4 : SimpleGraph V → Finset V → Finset V → ι → ℤ)
    (F6 : SimpleGraph V → Finset V → Finset V → κ → ℤ) (g : ℕ → ℕ) {B : ℕ} {G : SimpleGraph V}
    (cap : ∀ S, G.IsNClique 3 S → (nonNbr G S).card ≤ B) :
    0 ≤ ∑ U ∈ (univ : Finset V).powersetCard 8, side w F4 F6 g B (N - 7) G U := by
  unfold side
  rw [sum_add_distrib, sum_add_distrib]
  have s4 := sum_sc_nonneg h hN (by norm_num : 4 + 2 * 2 = 8) hL hw (F4 G)
  have s6 := sum_sc_nonneg h hN (by norm_num : 6 + 2 * 1 = 8) hL (fun j hj => hw j (by omega)) (F6 G)
  have c := sum_capScore_nonneg h (by omega) 3 (Wcap g G) (nonNbr G) B
    (fun R S => by unfold Wcap; split_ifs <;> positivity)
    (fun R S ne => by
      have : G.IsNClique 3 S := by
        by_contra no
        exact ne (if_neg no)
      exact_mod_cast cap S this)
  linarith

/-- Some window has a total of both sides that is not negative. -/
theorem exists_both [Fintype V] {N : ℕ} (h : Fintype.card V = N) (hN : 8 ≤ N) {w : ℕ → ℤ} {L : ℤ} (hL : 0 ≤ L)
    (hw : ∀ j ≤ 2, w j * ((N - 8 + j).choose j : ℤ) = L) (F4 : SimpleGraph V → Finset V → Finset V → ι → ℤ)
    (F6 : SimpleGraph V → Finset V → Finset V → κ → ℤ) (g : ℕ → ℕ) {B : ℕ}
    (cap : ∀ G : SimpleGraph V, ¬ HasRegGE G 7 → ∀ S, G.IsNClique 3 S → (nonNbr G S).card ≤ B) (G : SimpleGraph V) (no : ¬ HasRegGE G 7) :
    ∃ U ∈ (univ : Finset V).powersetCard 8, 0 ≤ side w F4 F6 g B (N - 7) G U + side w F4 F6 g B (N - 7) Gᶜ U := by
  have no' : ¬ HasRegGE Gᶜ 7 := fun ⟨S, c, r⟩ => no ⟨S, c, by simpa using r.compl⟩
  have s := sum_side_nonneg h hN hL hw F4 F6 g (cap G no)
  have s' := sum_side_nonneg h hN hL hw F4 F6 g (cap Gᶜ no')
  by_contra! neg
  have ne : ((univ : Finset V).powersetCard 8).Nonempty := powersetCard_nonempty.2 (by rw [card_univ, h]; exact hN)
  have := sum_neg neg ne
  rw [sum_add_distrib] at this
  linarith

/-- The weights correspond under a change of the vertex names. -/
theorem Wcap_map {X : Type*} [DecidableEq X] (g : ℕ → ℕ) (G : SimpleGraph V) (e : X ↪ V) (R S : Finset X) :
    Wcap g G (R.map e) (S.map e) = Wcap g (G.comap e) R S := by
  classical
  have p : Phi G (R.map e) (S.map e) = Phi (G.comap e) R S := by
    rw [map_eq_image, map_eq_image]; exact Phi_image G e.injective R S
  have q : G.IsNClique 3 (S.map e) ↔ (G.comap e).IsNClique 3 S := by
    rw [SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff, card_map]
    refine and_congr_left fun _ => ?_
    simp only [SimpleGraph.isClique_iff, Set.Pairwise, coe_map, Set.mem_image, mem_coe, SimpleGraph.comap_adj]
    constructor
    · intro h a ha b hb ne; exact h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne ne)
    · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ne; exact h ha hb fun z => ne (by rw [z])
  unfold Wcap
  rw [p]
  by_cases z : (G.comap e).IsNClique 3 S
  · rw [if_pos z, if_pos (q.2 z)]
  · rw [if_neg z, if_neg fun h => z (q.1 h)]

end N113
