import N113.EqvMain

/-! `N_7 <= 400`, for every larger graph too. -/

/-- **`N_7 <= 400`**: every graph on at least 400 vertices has a regular induced subgraph on exactly seven vertices. -/
theorem N113.N7_le_400 : ∀ m ≥ 400, ∀ G : SimpleGraph (Fin m), RegularCert.HasReg G 7 :=
  fun _ hm G => (N113.Eqv.N7_le_400 (G.comap (Fin.castLEEmb hm))).of_comap _

#print axioms N113.N7_le_400
