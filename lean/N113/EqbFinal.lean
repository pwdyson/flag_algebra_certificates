import N113.EqbMain
import N113.EqbLow
import N113.SmallUp

/-! The exact value 18 of eq6(4,4); written by `gen/smallfinal.sh eq44`. -/

/-- **eq6(4,4) = 18**: every graph on at least 18 vertices has a clique of 4 vertices, an independent set of 4 vertices or a regular induced subgraph on exactly six vertices,
and some graph on 17 vertices has none of them. -/
theorem N113.eq44_eq_18 :
    (∀ m ≥ 18, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 4 ∨ ¬ G.IndepSetFree 4 ∨ RegularCert.HasReg G 6) ∧
      ∃ G : SimpleGraph (Fin 17), G.CliqueFree 4 ∧ G.IndepSetFree 4 ∧ ¬ RegularCert.HasReg G 6 :=
  ⟨fun _ hm G => N113.SmallUp.up_HasReg (Fin.castLEEmb hm) G (N113.Eqb.upper _), N113.Eqb.low, N113.Eqb.lower⟩

#print axioms N113.eq44_eq_18
