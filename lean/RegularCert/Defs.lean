import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Card

/-!
# Regular induced subgraphs: definitions

`HasReg G k`: `G` has a regular induced subgraph on exactly `k` vertices.
`HasRegGE G k`: `G` has a regular induced subgraph on at least `k` vertices.
-/

namespace RegularCert

open Finset
open scoped Classical

variable {V W : Type*}

/-- The subgraph of `G` induced by the finite set `S` is regular: every vertex of `S` has the same number `d` of
neighbours in `S`. -/
def RegularOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ d : ℕ, ∀ v ∈ S, (S.filter (G.Adj v)).card = d

/-- `G` has a regular induced subgraph on exactly `k` vertices. -/
def HasReg (G : SimpleGraph V) (k : ℕ) : Prop := ∃ S : Finset V, S.card = k ∧ RegularOn G S

/-- `G` has a regular induced subgraph on at least `k` vertices. -/
def HasRegGE (G : SimpleGraph V) (k : ℕ) : Prop := ∃ S : Finset V, k ≤ S.card ∧ RegularOn G S

/-- `G` has a clique or an independent set on `k` vertices. -/
def HasHom (G : SimpleGraph V) (k : ℕ) : Prop := ∃ S : Finset V, G.IsNClique k S ∨ Gᶜ.IsNClique k S

theorem hasRegGE_iff {G : SimpleGraph V} {k : ℕ} : HasRegGE G k ↔ ∃ j, k ≤ j ∧ HasReg G j :=
  ⟨fun ⟨S, h, r⟩ => ⟨S.card, h, S, rfl, r⟩, fun ⟨_, h, S, e, r⟩ => ⟨S, e ▸ h, r⟩⟩

/-- An injective map carries a regular set of the pulled-back graph to a regular set. -/
theorem RegularOn.map {G : SimpleGraph V} {S : Finset W} (v : W ↪ V) (h : RegularOn (G.comap v) S) :
    RegularOn G (S.map v) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun x hx => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
  rw [Finset.filter_map, Finset.card_map]
  exact hd w hw

theorem HasReg.of_comap {G : SimpleGraph V} {k : ℕ} (v : W ↪ V) (h : HasReg (G.comap v) k) : HasReg G k := by
  obtain ⟨S, e, r⟩ := h
  exact ⟨S.map v, by simpa using e, r.map v⟩

theorem HasRegGE.of_comap {G : SimpleGraph V} {k : ℕ} (v : W ↪ V) (h : HasRegGE (G.comap v) k) :
    HasRegGE G k := by
  obtain ⟨S, e, r⟩ := h
  exact ⟨S.map v, by simpa using e, r.map v⟩

/-- The complement of a regular induced subgraph is regular. -/
theorem RegularOn.compl {G : SimpleGraph V} {S : Finset V} (h : RegularOn G S) : RegularOn Gᶜ S := by
  obtain ⟨d, hd⟩ := h
  refine ⟨S.card - 1 - d, fun v hv => ?_⟩
  have s : S.filter (G.Adj v) ⊆ S.erase v := fun x hx =>
    mem_erase.2 ⟨(G.ne_of_adj (mem_filter.1 hx).2).symm, (mem_filter.1 hx).1⟩
  refine (congrArg card (?_ : _ = (S.erase v) \ S.filter (G.Adj v))).trans ?_
  · ext x
    simp only [mem_filter, SimpleGraph.compl_adj, mem_sdiff, mem_erase]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨Ne.symm b, a⟩, fun h => c h.2⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, Ne.symm a, fun h => c ⟨b, h⟩⟩
  · rw [card_sdiff_of_subset s, hd v hv, card_erase_of_mem hv]

theorem HasReg.compl {G : SimpleGraph V} {k : ℕ} (h : HasReg G k) : HasReg Gᶜ k := by
  obtain ⟨S, e, r⟩ := h; exact ⟨S, e, r.compl⟩

/-- A clique is regular. -/
theorem regularOn_of_isClique {G : SimpleGraph V} {S : Finset V} (h : G.IsClique S) : RegularOn G S := by
  refine ⟨S.card - 1, fun v hv => ?_⟩
  rw [← card_erase_of_mem hv]
  congr 1
  ext x
  simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨a, b⟩ => ⟨(G.ne_of_adj b).symm, a⟩, fun ⟨a, b⟩ => ⟨b, h hv b (Ne.symm a)⟩⟩

theorem HasHom.hasReg {G : SimpleGraph V} {k : ℕ} (h : HasHom G k) : HasReg G k := by
  obtain ⟨S, h | h⟩ := h
  · exact ⟨S, h.card_eq, regularOn_of_isClique h.isClique⟩
  · exact ⟨S, h.card_eq, by simpa using (regularOn_of_isClique h.isClique).compl⟩

end RegularCert
