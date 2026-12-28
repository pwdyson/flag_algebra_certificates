import N113.Rep

/-! The sign of the middle digit of a packed total with 32 digits of 72 bits (as `Rep.negT` in `MainScore.lean`, which has 64 digits). For hosts so large that the weights
do not leave enough room in digits of 64 bits (`Score480.lean`). -/

namespace N113

open N46 (entry_neg)

/-- The digit at bit `m` of a number read modulo `2^b` is negative, by a margin of `2^t`. -/
def negBit (b m t z : Nat) : Bool := Nat.blt (Nat.shiftLeft (Nat.pow 2 t) m) (Nat.land (Nat.add z (Nat.shiftLeft 1 m)) (Nat.sub (Nat.pow 2 b) 1))

/-- The middle digit is negative, by a margin that covers all lower digits. -/
def neg72 (z : Nat) : Bool := negBit 2304 2232 70 z

theorem Rep.neg_of_blt {D n t z : ℕ} {C S : ℤ} (hD : t + 1 ≤ D) (hn : 0 < n) (h : Rep D n z C S) (hC : C ≤ 2 ^ t - 2)
    (T : Nat.blt (Nat.shiftLeft (Nat.pow 2 t) (D * (n - 1))) (Nat.land (Nat.add z (Nat.shiftLeft 1 (D * (n - 1)))) (Nat.sub (Nat.pow 2 (D * n)) 1)) = true) :
    S < 0 := by
  obtain ⟨s, b, c, rfl⟩ := h
  have key : 2 ^ t * 2 ^ (D * (n - 1)) < (z + 2 ^ (D * (n - 1))) % 2 ^ (D * n) := by
    have T := Nat.le_of_ble_eq_true T
    rw [N46.land_pred] at T
    have e1 : Nat.shiftLeft (Nat.pow 2 t) (D * (n - 1)) = 2 ^ t * 2 ^ (D * (n - 1)) := Nat.shiftLeft_eq _ _
    have e2 : Nat.shiftLeft 1 (D * (n - 1)) = 2 ^ (D * (n - 1)) := (Nat.shiftLeft_eq _ _).trans (one_mul _)
    rw [e1, e2] at T
    exact T
  have n1 : n - 1 + 1 = n := by omega
  have big : (2 : ℤ) ^ t - 2 + 2 < 2 ^ D := by
    rw [sub_add_cancel]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
  refine N46.entry_neg (B := 2 ^ D) (C := 2 ^ t - 2) (z := z) (n := 2 * n) (m := n - 1) big (by omega) (fun i => (b i).trans hC) ?_ ?_
  · rw [n1]; exact c
  · rw [n1, sub_add_cancel, ← pow_mul, ← pow_mul]
    exact_mod_cast key

theorem Rep.neg72 {z : ℕ} {C S : ℤ} (h : Rep 72 32 z C S) (hC : C ≤ 2 ^ 70 - 2) (t : N113.neg72 z = true) : S < 0 := by
  have g : ∀ b m : ℕ, b = 72 * 32 → m = 72 * (32 - 1) → negBit b m 70 z = true → S < 0 := by
    rintro _ _ rfl rfl T
    exact h.neg_of_blt (by norm_num) (by norm_num) hC T
  unfold N113.neg72 at t
  exact g 2304 2232 (by norm_num) (by norm_num) t

end N113
