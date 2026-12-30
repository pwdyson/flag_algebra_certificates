import N113.G16Main
import N113.G16Low
import N113.SmallUp

/-! The exact value 16 of ge6(4,5); written by `gen/smallfinal.sh ge45`. -/

/-- **ge6(4,5) = 16**: every graph on at least 16 vertices has a clique of 4 vertices, an independent set of 5 vertices or a regular induced subgraph on at least six vertices,
and some graph on 15 vertices has none of them. -/
theorem N113.ge45_eq_16 :
    (∀ m ≥ 16, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 4 ∨ ¬ G.IndepSetFree 5 ∨ RegularCert.HasRegGE G 6) ∧
      ∃ G : SimpleGraph (Fin 15), G.CliqueFree 4 ∧ G.IndepSetFree 5 ∧ ¬ RegularCert.HasRegGE G 6 :=
  ⟨fun _ hm G => N113.SmallUp.up_HasRegGE (Fin.castLEEmb hm) G (N113.G16.upper _), N113.G16.low, N113.G16.lower⟩

#print axioms N113.ge45_eq_16
