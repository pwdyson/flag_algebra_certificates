import N113.EqcMain
import N113.EqcLow
import N113.SmallUp

/-! The exact value 12 of eq6(3,5); written by `gen/smallfinal.sh eq35`. -/

/-- **eq6(3,5) = 12**: every graph on at least 12 vertices has a clique of 3 vertices, an independent set of 5 vertices or a regular induced subgraph on exactly six vertices,
and some graph on 11 vertices has none of them. -/
theorem N113.eq35_eq_12 :
    (∀ m ≥ 12, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 3 ∨ ¬ G.IndepSetFree 5 ∨ RegularCert.HasReg G 6) ∧
      ∃ G : SimpleGraph (Fin 11), G.CliqueFree 3 ∧ G.IndepSetFree 5 ∧ ¬ RegularCert.HasReg G 6 :=
  ⟨fun _ hm G => N113.SmallUp.up_HasReg (Fin.castLEEmb hm) G (N113.Eqc.upper _), N113.Eqc.low, N113.Eqc.lower⟩

#print axioms N113.eq35_eq_12
