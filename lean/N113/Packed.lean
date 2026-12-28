import N46.Vectors

/-!
# Packed vectors with any digit size, length and bound

`N46/Vectors.lean` with parameters: `D` bits per digit, `n` digits, entries at most `K` in size.
-/

namespace N113

open Finset
open N46 (force force_eq pack sum_digits)

def ones (w : Nat) : Nat := Nat.sub (Nat.pow 2 w) 1
def bias (D n K : Nat) : Nat := Nat.mul (Nat.div (ones (Nat.mul D n)) (ones D)) K
def shifted (D n K x : Nat) : Nat := Nat.land (Nat.add x (bias D n K)) (ones (Nat.mul D n))
def digit (D w i : Nat) : Nat := Nat.land (Nat.shiftRight w (Nat.mul D i)) (ones D)

/-- Digits `0, .., m-1` are at most `2 K` and equal to their mirror images. -/
def okDigits (D n K w : Nat) : Nat → Bool
  | 0 => true
  | m+1 => force (digit D w m) (fun d => Nat.ble d (Nat.mul 2 K) && Nat.beq d (digit D w (Nat.sub (Nat.sub n 1) m))) && okDigits D n K w m

def okVec (D n K x : Nat) : Bool := force (shifted D n K x) fun w => okDigits D n K w n

theorem okDigits_spec {D n K w m : ℕ} (h : okDigits D n K w m = true) :
    ∀ i < m, digit D w i ≤ 2 * K ∧ digit D w i = digit D w (n - 1 - i) := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [okDigits, force_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2⟩

/-- The integer vector that a packed number stands for. -/
def entry (D n K x i : ℕ) : ℤ := (digit D (shifted D n K x) i : ℤ) - K

theorem land_ones (a w : ℕ) : Nat.land a (ones w) = a % 2 ^ w := Nat.and_two_pow_sub_one_eq_mod a w

theorem digit_div (D w i : ℕ) : digit D w i = w / (2 ^ D) ^ i % 2 ^ D := by
  unfold digit
  rw [land_ones]
  change (w >>> (D * i)) % _ = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]

theorem shifted_eq (D n K x : ℕ) : shifted D n K x = (x + bias D n K) % (2 ^ D) ^ n := by
  unfold shifted
  rw [land_ones, ← pow_mul]
  rfl

theorem bias_eq {D : ℕ} (hD : 0 < D) (n K : ℕ) : (bias D n K : ℤ) = ∑ i ∈ range n, (K : ℤ) * ((2 : ℤ) ^ D) ^ i := by
  have h : bias D n K = (∑ i ∈ range n, (2 ^ D) ^ i) * K := by
    rw [Nat.geomSum_eq (by calc 2 = 2 ^ 1 := rfl
                             _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD), ← pow_mul]
    rfl
  rw [h, ← mul_sum]
  push_cast
  ring

/-- What `okVec` gives. -/
theorem entry_spec {D n K x : ℕ} (hD : 0 < D) (h : okVec D n K x = true) :
    (∀ i < n, |entry D n K x i| ≤ K) ∧ (∀ i < n, entry D n K x (n - 1 - i) = entry D n K x i) ∧
      (x : ℤ) ≡ pack (2 ^ D) n (entry D n K x) [ZMOD (2 ^ D) ^ n] := by
  rw [okVec, force_eq] at h
  have d := okDigits_spec h
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · have := (d i hi).1
    unfold entry
    rw [abs_le]
    constructor <;> omega
  · unfold entry; rw [(d i hi).2]
  · have p : (0 : ℕ) < (2 ^ D) ^ n := by positivity
    have s := sum_digits (shifted D n K x) n (2 ^ D)
    rw [Nat.div_eq_of_lt (by rw [shifted_eq]; exact Nat.mod_lt _ p), zero_mul, add_zero] at s
    have e : pack (2 ^ D) n (entry D n K x) = (shifted D n K x : ℤ) - bias D n K := by
      rw [bias_eq hD]
      conv_rhs => rw [← s]
      simp only [pack, entry, digit_div, sub_mul, sum_sub_distrib]
      push_cast
      rfl
    rw [e, shifted_eq]
    have m : (((x + bias D n K) % (2 ^ D) ^ n : ℕ) : ℤ) ≡ (x : ℤ) + bias D n K [ZMOD (2 ^ D) ^ n] := by
      rw [Int.natCast_mod]
      push_cast
      exact Int.mod_modEq _ _
    have := m.symm.sub (Int.ModEq.refl (bias D n K : ℤ))
    rwa [add_sub_cancel_right] at this

theorem okVec_zero {D n K : ℕ} (hD : 0 < D) (h : okVec D n K 0 = true) : okVec D n K 0 = true := h

end N113
