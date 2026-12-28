import RegularCert.Defs
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! A clique, an independent set or a regular induced subgraph of an induced subgraph is one of the graph. -/

namespace N113.SmallUp

open Finset RegularCert

variable {V W : Type*} {r s k : ℕ}

theorem clique (f : W ↪ V) (G : SimpleGraph V) (h : G.CliqueFree r) : (G.comap f).CliqueFree r := by
  refine fun S hS => h (S.map f) ⟨?_, by rw [card_map]; exact hS.2⟩
  intro a ha b hb ne
  obtain ⟨x, hx, rfl⟩ := mem_map.1 (mem_coe.1 ha)
  obtain ⟨y, hy, rfl⟩ := mem_map.1 (mem_coe.1 hb)
  exact hS.1 hx hy fun e => ne (by rw [e])

theorem indep (f : W ↪ V) (G : SimpleGraph V) (h : G.IndepSetFree s) : (G.comap f).IndepSetFree s := by
  refine fun S hS => h (S.map f) ⟨?_, by rw [card_map]; exact hS.2⟩
  intro a ha b hb ne
  obtain ⟨x, hx, rfl⟩ := mem_map.1 (mem_coe.1 ha)
  obtain ⟨y, hy, rfl⟩ := mem_map.1 (mem_coe.1 hb)
  exact hS.1 hx hy fun e => ne (by rw [e])

theorem up_HasRegGE (f : W ↪ V) (G : SimpleGraph V) (h : ¬ (G.comap f).CliqueFree r ∨ ¬ (G.comap f).IndepSetFree s ∨ HasRegGE (G.comap f) k) :
    ¬ G.CliqueFree r ∨ ¬ G.IndepSetFree s ∨ HasRegGE G k :=
  h.imp (mt (clique f G)) (Or.imp (mt (indep f G)) fun h => h.of_comap f)

theorem up_HasReg (f : W ↪ V) (G : SimpleGraph V) (h : ¬ (G.comap f).CliqueFree r ∨ ¬ (G.comap f).IndepSetFree s ∨ HasReg (G.comap f) k) :
    ¬ G.CliqueFree r ∨ ¬ G.IndepSetFree s ∨ HasReg G k :=
  h.imp (mt (clique f G)) (Or.imp (mt (indep f G)) fun h => h.of_comap f)

end N113.SmallUp
