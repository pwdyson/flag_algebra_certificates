import N113.GeaFinal
import N113.EqaFinal

/-!
# ge6(3,6) and eq6(3,6) without the independent set

Six independent vertices are a regular induced subgraph (degree 0), so the independent set in the definition of ge6(3,6) and
eq6(3,6) says nothing new: 14 is also the smallest order at which a triangle or the regular subgraph is certain.
-/

namespace N113

open RegularCert

/-- An independent set of `k` vertices is a regular induced subgraph on `k` vertices. -/
theorem hasReg_of_indep {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : ¬ G.IndepSetFree k) : HasReg G k := by
  classical
  obtain ⟨S, c, r⟩ := SmallLower.of_indep h
  exact ⟨S, c, 0, fun v hv => by convert r v hv⟩

/-- **Every graph on at least 14 vertices has a triangle or a regular induced subgraph on at least six vertices**, and 14 is the smallest such number. -/
theorem triangle_or_regGE :
    (∀ m ≥ 14, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 3 ∨ HasRegGE G 6) ∧
      ∃ G : SimpleGraph (Fin 13), G.CliqueFree 3 ∧ ¬ HasRegGE G 6 := by
  refine ⟨fun m hm G => (ge36_eq_14.1 m hm G).imp_right fun h => h.elim (fun i => hasRegGE_iff.2 ⟨6, le_rfl, hasReg_of_indep i⟩) id, ?_⟩
  obtain ⟨G, a, _, c⟩ := ge36_eq_14.2
  exact ⟨G, a, c⟩

/-- **Every graph on at least 14 vertices has a triangle or a regular induced subgraph on exactly six vertices**, and 14 is the smallest such number. -/
theorem triangle_or_reg :
    (∀ m ≥ 14, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 3 ∨ HasReg G 6) ∧
      ∃ G : SimpleGraph (Fin 13), G.CliqueFree 3 ∧ ¬ HasReg G 6 := by
  refine ⟨fun m hm G => (eq36_eq_14.1 m hm G).imp_right fun h => h.elim hasReg_of_indep id, ?_⟩
  obtain ⟨G, a, _, c⟩ := eq36_eq_14.2
  exact ⟨G, a, c⟩

end N113

#print axioms N113.triangle_or_regGE
#print axioms N113.triangle_or_reg
