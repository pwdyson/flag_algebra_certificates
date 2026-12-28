import N113.GfaMain
import N113.GfaLow
import N113.SmallUp

/-! The exact value 13 of ge6(4,4); written by `gen/smallfinal.sh ge44`. -/

/-- **ge6(4,4) = 13**: every graph on at least 13 vertices has a clique of 4 vertices, an independent set of 4 vertices or a regular induced subgraph on at least six vertices,
and some graph on 12 vertices has none of them. -/
theorem N113.ge44_eq_13 :
    (∀ m ≥ 13, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 4 ∨ ¬ G.IndepSetFree 4 ∨ RegularCert.HasRegGE G 6) ∧
      ∃ G : SimpleGraph (Fin 12), G.CliqueFree 4 ∧ G.IndepSetFree 4 ∧ ¬ RegularCert.HasRegGE G 6 :=
  ⟨fun _ hm G => N113.SmallUp.up_HasRegGE (Fin.castLEEmb hm) G (N113.Gfa.upper _), N113.Gfa.low, N113.Gfa.lower⟩

#print axioms N113.ge44_eq_13
