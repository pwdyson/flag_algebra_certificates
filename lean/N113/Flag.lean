import N113.Counting
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Flags with labelled roots, and windows as graphs on `Fin 8`

`vec` gives a vector for every graph on `k` roots and `l` tail vertices; it must not depend on the order of the tail (`Inv`). `F vec G f P`
is the vector of the roots `f` and the tail set `P` in `G`. `score_map`: the score of a window is that of the graph on `Fin 8` it induces.
-/

namespace N113

open Finset

variable {V X ι : Type*} [Fintype ι] {k l : ℕ}

/-- The graph on roots and tail. -/
def pat (G : SimpleGraph V) (f : Fin k → V) (t : Fin l → V) : SimpleGraph (Fin k ⊕ Fin l) := G.comap (Sum.elim f t)

/-- The vector does not depend on the order of the tail. -/
def Inv (vec : SimpleGraph (Fin k ⊕ Fin l) → ι → ℤ) : Prop :=
  ∀ H (s : Equiv.Perm (Fin l)), vec (H.comap (Sum.map id s)) = vec H

/-- `t` lists the set `P`. -/
def Tail (t : Fin l → V) (P : Finset V) : Prop := Function.Injective t ∧ ∀ x, x ∈ P ↔ ∃ i, t i = x

open scoped Classical in
noncomputable def F (vec : SimpleGraph (Fin k ⊕ Fin l) → ι → ℤ) (G : SimpleGraph V) (f : Fin k → V) (P : Finset V) (i : ι) : ℤ :=
  if h : ∃ t : Fin l → V, Tail t P then vec (pat G f h.choose) i else 0

theorem F_eq {vec : SimpleGraph (Fin k ⊕ Fin l) → ι → ℤ} (inv : Inv vec) (G : SimpleGraph V) (f : Fin k → V) {t : Fin l → V}
    {P : Finset V} (h : Tail t P) : F vec G f P = vec (pat G f t) := by
  have ex : ∃ t : Fin l → V, Tail t P := ⟨t, h⟩
  have h' := ex.choose_spec
  have all : ∀ i, ∃ j, t j = ex.choose i := fun i => (h.2 _).1 ((h'.2 _).2 ⟨i, rfl⟩)
  choose p hp using all
  have pinj : Function.Injective p := fun a b hab => h'.1 (by rw [← hp a, ← hp b, hab])
  let s : Equiv.Perm (Fin l) := Equiv.ofBijective p (Finite.injective_iff_bijective.1 pinj)
  funext i
  rw [F, dif_pos ex, ← inv (pat G f t) s]
  congr 1
  congr 1
  unfold pat
  rw [SimpleGraph.comap_comap]
  congr 1
  funext x
  rcases x with x | x
  · rfl
  · exact (hp x).symm

theorem Tail.map {t : Fin l → X} {P : Finset X} (h : Tail t P) (e : X ↪ V) : Tail (e ∘ t) (P.map e) := by
  refine ⟨e.injective.comp h.1, fun x => ?_⟩
  simp only [mem_map, h.2, Function.comp]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩

theorem exists_tail (P : Finset V) (h : P.card = l) : ∃ t : Fin l → V, Tail t P := by
  subst h
  refine ⟨fun i => (P.equivFin.symm i : V), fun a b hab => P.equivFin.symm.injective (Subtype.ext hab), fun x => ?_⟩
  constructor
  · intro hx; exact ⟨P.equivFin ⟨x, hx⟩, by simp⟩
  · rintro ⟨i, rfl⟩; exact (P.equivFin.symm i).2

theorem F_map {vec : SimpleGraph (Fin k ⊕ Fin l) → ι → ℤ} (inv : Inv vec) (G : SimpleGraph V) (e : X ↪ V) (f : Fin k → X)
    {P : Finset X} (h : P.card = l) : F vec G (e ∘ f) (P.map e) = F vec (G.comap e) f P := by
  obtain ⟨t, ht⟩ := exists_tail P h
  rw [F_eq inv G _ (ht.map e), F_eq inv _ _ ht]
  congr 1
  unfold pat
  rw [SimpleGraph.comap_comap]
  congr 1
  funext x
  rcases x with x | x <;> rfl

variable [DecidableEq V] [Fintype V] [DecidableEq X] [Fintype X]

/-- **The score of a window is the score of the graph it induces**, read on any type `X` in bijection with the window. -/
theorem score_map {vec : SimpleGraph (Fin k ⊕ Fin l) → ι → ℤ} (inv : Inv vec) (w : ℕ → ℤ) (G : SimpleGraph V) (e : X ↪ V) :
    score l w (F vec G) (univ.map e) = score l w (F vec (G.comap e)) univ := by
  classical
  have tails : ∀ f : Fin k → X, ((univ.map e) \ rts (e ∘ f)).powersetCard l = ((univ \ rts f).powersetCard l).map (mapEmbedding e).toEmbedding := by
    intro f
    rw [← powersetCard_map]
    congr 1
    ext x
    simp only [rts, mem_sdiff, mem_map, mem_univ, true_and, mem_image, Function.comp]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩; exact ⟨a, fun ⟨i, hi⟩ => h ⟨i, by rw [hi]⟩, rfl⟩
    · rintro ⟨a, h, rfl⟩; exact ⟨⟨a, rfl⟩, fun ⟨i, hi⟩ => h ⟨i, e.injective hi⟩⟩
  unfold score
  symm
  refine sum_nbij (fun f => e ∘ f) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    refine ⟨e.injective.comp hf.1, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact mem_map_of_mem _ (mem_univ _)
  · intro f _ g _ h
    funext i; exact e.injective (congrFun h i)
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg
    have ex : ∀ i, ∃ a, e a = g i := fun i => by
      obtain ⟨a, -, h⟩ := mem_map.1 (hg.2 (mem_image_of_mem g (mem_univ i))); exact ⟨a, h⟩
    choose f hf using ex
    refine ⟨f, ?_, funext hf⟩
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨fun a b hab => hg.1 (by rw [← hf a, ← hf b, hab]), subset_univ _⟩
  · intro f _
    rw [tails, sum_map]
    refine sum_congr rfl fun P hP => ?_
    rw [sum_map]
    refine sum_congr rfl fun Q hQ => ?_
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, dot]
    rw [← map_inter, card_map, F_map inv G e f (mem_powersetCard.1 hP).2, F_map inv G e f (mem_powersetCard.1 hQ).2]

end N113
