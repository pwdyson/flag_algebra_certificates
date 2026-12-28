import N113.Flag

/-!
# Cap terms on a window, read on `Fin 8`; the common non-neighbours of a set

`capScore_map`: if the weights and the sets `P S` of `V` and `X` correspond under `e`, so do the cap scores. `nonNbr G S`: the
vertices outside `S` with no neighbour in `S`.
-/

namespace N113

open Finset

variable {V X : Type*} [DecidableEq V] [DecidableEq X]

theorem capScore_map [Fintype X] (e : X ↪ V) (c : ℕ) {W : Finset V → Finset V → ℤ} {W' : Finset X → Finset X → ℤ}
    {P : Finset V → Finset V} {P' : Finset X → Finset X} (hW : ∀ R S, S ⊆ R → W (R.map e) (S.map e) = W' R S)
    (hP : ∀ S x, e x ∈ P (S.map e) ↔ x ∈ P' S) (B M : ℤ) :
    capScore c W P B M (univ.map e) = capScore c W' P' B M univ := by
  unfold capScore
  rw [sum_map]
  refine sum_congr rfl fun v _ => ?_
  have er : (univ.map e).erase (e v) = (univ.erase v).map e := (map_erase e univ v).symm
  rw [er, powersetCard_map, sum_map]
  refine sum_congr rfl fun S hS => ?_
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  have i : P (S.map e) ∩ (univ.erase v).map e = (P' S ∩ univ.erase v).map e := by
    ext x
    simp only [mem_inter, mem_map]
    constructor
    · rintro ⟨h, a, ha, rfl⟩; exact ⟨a, ⟨(hP S a).1 h, ha⟩, rfl⟩
    · rintro ⟨a, ⟨h, ha⟩, rfl⟩; exact ⟨(hP S a).2 h, a, ha, rfl⟩
  rw [hW _ _ (mem_powersetCard.1 hS).1, i, card_map]
  simp only [hP]

open scoped Classical in
/-- The common non-neighbours of `S`, outside `S`. -/
noncomputable def nonNbr [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  univ.filter fun x => x ∉ S ∧ ∀ s ∈ S, ¬ G.Adj x s

theorem mem_nonNbr [Fintype V] {G : SimpleGraph V} {S : Finset V} {x : V} :
    x ∈ nonNbr G S ↔ x ∉ S ∧ ∀ s ∈ S, ¬ G.Adj x s := by simp [nonNbr]

theorem nonNbr_map [Fintype V] [Fintype X] (G : SimpleGraph V) (e : X ↪ V) (S : Finset X) (x : X) :
    e x ∈ nonNbr G (S.map e) ↔ x ∈ nonNbr (G.comap e) S := by
  simp only [mem_nonNbr, mem_map', forall_mem_map, SimpleGraph.comap_adj]

end N113
