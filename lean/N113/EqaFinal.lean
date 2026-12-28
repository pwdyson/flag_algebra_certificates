import N113.EqaMain
import N113.EqaLow
import N113.SmallUp

/-! The exact value 14 of eq6(3,6); written by `gen/smallfinal.sh eq36`. -/

/-- **eq6(3,6) = 14**: every graph on at least 14 vertices has a clique of 3 vertices, an independent set of 6 vertices or a regular induced subgraph on exactly six vertices,
and some graph on 13 vertices has none of them. -/
theorem N113.eq36_eq_14 :
    (∀ m ≥ 14, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 3 ∨ ¬ G.IndepSetFree 6 ∨ RegularCert.HasReg G 6) ∧
      ∃ G : SimpleGraph (Fin 13), G.CliqueFree 3 ∧ G.IndepSetFree 6 ∧ ¬ RegularCert.HasReg G 6 :=
  ⟨fun _ hm G => N113.SmallUp.up_HasReg (Fin.castLEEmb hm) G (N113.Eqa.upper _), N113.Eqa.low, N113.Eqa.lower⟩

#print axioms N113.eq36_eq_14
