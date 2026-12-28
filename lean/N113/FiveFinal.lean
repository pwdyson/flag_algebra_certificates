import N113.FiveMain
import N113.FiveLower

/-! `N_{>=5} = 17`: both bounds together. -/

/-- **`N_{>=5} = 17`**: every graph on at least 17 vertices has a regular induced subgraph on five or more vertices, and some graph on 16 vertices has none. -/
theorem N113.Nge5_eq_17 : (∀ m ≥ 17, ∀ G : SimpleGraph (Fin m), RegularCert.HasRegGE G 5) ∧ ∃ G : SimpleGraph (Fin 16), ¬ RegularCert.HasRegGE G 5 :=
  ⟨fun _ hm G => (N113.Five.Nge5_le_17 (G.comap (Fin.castLEEmb hm))).of_comap _, N113.FiveLower.G, N113.FiveLower.no_reg⟩

#print axioms N113.Nge5_eq_17
