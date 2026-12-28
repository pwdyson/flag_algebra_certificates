import N113.GeaMain
import N113.GeaLow
import N113.SmallUp

/-! The exact value 14 of ge6(3,6); written by `gen/smallfinal.sh ge36`. -/

/-- **ge6(3,6) = 14**: every graph on at least 14 vertices has a clique of 3 vertices, an independent set of 6 vertices or a regular induced subgraph on at least six vertices,
and some graph on 13 vertices has none of them. -/
theorem N113.ge36_eq_14 :
    (∀ m ≥ 14, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 3 ∨ ¬ G.IndepSetFree 6 ∨ RegularCert.HasRegGE G 6) ∧
      ∃ G : SimpleGraph (Fin 13), G.CliqueFree 3 ∧ G.IndepSetFree 6 ∧ ¬ RegularCert.HasRegGE G 6 :=
  ⟨fun _ hm G => N113.SmallUp.up_HasRegGE (Fin.castLEEmb hm) G (N113.Gea.upper _), N113.Gea.low, N113.Gea.lower⟩

#print axioms N113.ge36_eq_14
