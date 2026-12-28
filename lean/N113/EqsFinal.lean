import N113.EqsMain

/-! `N_6 <= 39`, for every larger graph too. -/

/-- **`N_6 <= 39`**: every graph on at least 39 vertices has a regular induced subgraph on exactly six vertices. -/
theorem N113.N6_le_39 : ∀ m ≥ 39, ∀ G : SimpleGraph (Fin m), RegularCert.HasReg G 6 :=
  fun _ hm G => (N113.Eqs.N6_le_39 (G.comap (Fin.castLEEmb hm))).of_comap _

#print axioms N113.N6_le_39
