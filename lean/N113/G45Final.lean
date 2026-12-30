import N113.G45Main
import N113.G45Low
import N113.SmallUp

/-! The exact value 19 of eq6(4,5); written by `gen/smallfinal.sh eq45`. -/

/-- **eq6(4,5) = 19**: every graph on at least 19 vertices has a clique of 4 vertices, an independent set of 5 vertices or a regular induced subgraph on exactly six vertices,
and some graph on 18 vertices has none of them. -/
theorem N113.eq45_eq_19 :
    (∀ m ≥ 19, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree 4 ∨ ¬ G.IndepSetFree 5 ∨ RegularCert.HasReg G 6) ∧
      ∃ G : SimpleGraph (Fin 18), G.CliqueFree 4 ∧ G.IndepSetFree 5 ∧ ¬ RegularCert.HasReg G 6 :=
  ⟨fun _ hm G => N113.SmallUp.up_HasReg (Fin.castLEEmb hm) G (N113.G45.upper _), N113.G45.low, N113.G45.lower⟩

#print axioms N113.eq45_eq_19
