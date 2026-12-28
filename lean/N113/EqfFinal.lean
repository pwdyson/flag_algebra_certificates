import N113.EqfMain

/-! `N_5 <= 23`, for every larger graph too. -/

/-- **`N_5 <= 23`**: every graph on at least 23 vertices has a regular induced subgraph on exactly five vertices. -/
theorem N113.N5_le_23 : ∀ m ≥ 23, ∀ G : SimpleGraph (Fin m), RegularCert.HasReg G 5 :=
  fun _ hm G => (N113.Eqf.N5_le_23 (G.comap (Fin.castLEEmb hm))).of_comap _

#print axioms N113.N5_le_23
