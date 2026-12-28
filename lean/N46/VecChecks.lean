import N46.Vectors
/-! The kernel checks of the eleven tables. -/
namespace N46
set_option maxRecDepth 100000
theorem ok0 : okTable vec0 256 = true := by decide +kernel
theorem ok1 : okTable vec1 256 = true := by decide +kernel
theorem ok2 : okTable vec2 256 = true := by decide +kernel
theorem ok3 : okTable vec3 256 = true := by decide +kernel
theorem ok4 : okTable vec4 256 = true := by decide +kernel
theorem ok5 : okTable vec5 256 = true := by decide +kernel
theorem ok6 : okTable vec6 256 = true := by decide +kernel
theorem ok7 : okTable vec7 256 = true := by decide +kernel
theorem ok8 : okTable vec8 256 = true := by decide +kernel
theorem ok9 : okTable vec9 256 = true := by decide +kernel
theorem ok10 : okTable vec10 256 = true := by decide +kernel

theorem all_ok : vecs.All fun t => okTable t 256 = true := by
  simp only [vecs, Tree.All, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, and_self]

theorem label_lt (c : ℕ) : label c < 256 := by
  unfold label
  change _ &&& (2 ^ 8 - 1) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by norm_num)

theorem okVec_vecN (c : ℕ) : okVec (vecN c) = true := okTable_spec (all_ok.get _) _ (label_lt c)

end N46
