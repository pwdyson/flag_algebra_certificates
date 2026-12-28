import N113.GecMain
import N113.GecLow
import N113.SmallUp

/-! The exact value 11 of ge6(3,5); written by `gen/smallfinal.sh ge35`. -/

/-- **ge6(3,5) = 11**: every graph on at least 11 vertices has a clique of 3 vertices, an independent set of 5 vertices or a regular induced subgraph on at least six vertices,
and some graph on 10 vertices has none of them. -/
theorem N113.ge35_eq_11 :
    (∀ m ≥ 11, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 3 ∨ ¬ G.IndepSetFree 5 ∨ RegularCert.HasRegGE G 6) ∧
      ∃ G : SimpleGraph (Fin 10), G.CliqueFree 3 ∧ G.IndepSetFree 5 ∧ ¬ RegularCert.HasRegGE G 6 :=
  ⟨fun _ hm G => N113.SmallUp.up_HasRegGE (Fin.castLEEmb hm) G (N113.Gec.upper _), N113.Gec.low, N113.Gec.lower⟩

#print axioms N113.ge35_eq_11
