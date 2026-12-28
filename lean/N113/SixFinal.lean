import N113.SixMain

/-! `N_{>=6} <= 33`, for every larger graph too. -/

/-- **`N_{>=6} <= 33`**: every graph on at least 33 vertices has a regular induced subgraph on six or more vertices. -/
theorem N113.Nge6_le_33 : ∀ m ≥ 33, ∀ G : SimpleGraph (Fin m), RegularCert.HasRegGE G 6 :=
  fun _ hm G => (N113.Six.Nge6_le_33 (G.comap (Fin.castLEEmb hm))).of_comap _

#print axioms N113.Nge6_le_33
