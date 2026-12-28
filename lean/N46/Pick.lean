import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
import N46.Eval

/-!
# One multiplication picks fifteen bits

`spread a 28` has bit `i` of `a` as digit `i` to the base `2^15`. Multiplied by `sum_j 2^j * D^(27 - p j)` its digit number 27 is
`sum_j (bit (p j) of a) * 2^j`: all digits of the product are below `2^15`, so nothing is carried.
-/

namespace N46

open Finset

/-- Bit `i` of `a` as a number. -/
def nbit (a i : ℕ) : ℕ := (a.testBit i).toNat

theorem nbit_le (a i : ℕ) : nbit a i ≤ 1 := Bool.toNat_le _

theorem land_shift_one (a i : ℕ) : Nat.land (Nat.shiftRight a i) 1 = nbit a i := by
  change (a >>> i) &&& 1 = _
  rw [Nat.and_one_is_mod, nbit, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h | h <;> simp [h]

theorem land_mask (a n : ℕ) : Nat.land a (2 ^ n - 1) = a % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod a n

theorem spread_eq (a n : ℕ) : spread a n = ∑ i ∈ range n, nbit a i * (2 ^ 15) ^ i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spread, ih, sum_range_succ, land_shift_one, add_comm]
    change nbit a n <<< (15 * n) + _ = _
    rw [Nat.shiftLeft_eq, pow_mul]

theorem digits_lt {D : ℕ} (c : ℕ → ℕ) (h : ∀ e, c e < D) (n : ℕ) : ∑ e ∈ range n, c e * D ^ e < D ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have := h n
    have p : 0 < D ^ n := pow_pos (by omega) n
    nlinarith

/-- A digit of a number written with digits below the base. -/
theorem digit_eq {D : ℕ} (c : ℕ → ℕ) (h : ∀ e, c e < D) {m n : ℕ} (hm : m < n) :
    (∑ e ∈ range n, c e * D ^ e) / D ^ m % D = c m := by
  have p : 0 < D ^ m := pow_pos (by have := h 0; omega) m
  have split : ∑ e ∈ range n, c e * D ^ e =
      ∑ e ∈ range m, c e * D ^ e + D ^ m * (c m + D * ∑ e ∈ range (n - (m + 1)), c (m + 1 + e) * D ^ e) := by
    rw [← sum_range_add_sum_Ico _ (by omega : m + 1 ≤ n), sum_range_succ, sum_Ico_eq_sum_range, add_assoc]
    congr 1
    rw [mul_add, mul_comm (c m)]
    congr 1
    simp only [mul_sum]
    exact sum_congr rfl fun e _ => by ring
  rw [split, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt (digits_lt c h m), zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (h m)]

/-- The multiplier for the places `p 0, .., p 14`. -/
def gather (p : ℕ → ℕ) : ℕ := ∑ j ∈ range 15, 2 ^ (15 * (27 - p j) + j)

theorem pick_eq (a : ℕ) (p : ℕ → ℕ) (hp : ∀ j < 15, p j < 28) :
    pick (spread a 28) (gather p) = ∑ j ∈ range 15, nbit a (p j) * 2 ^ j := by
  let c : ℕ → ℕ := fun e => ∑ j ∈ range 15, (if 27 ≤ e + p j ∧ e + p j < 55 then nbit a (e + p j - 27) else 0) * 2 ^ j
  have hc : ∀ e, c e < 2 ^ 15 := fun e => by
    refine lt_of_le_of_lt (sum_le_sum (g := fun j => 2 ^ j) fun j _ => ?_) (by decide)
    have : (if 27 ≤ e + p j ∧ e + p j < 55 then nbit a (e + p j - 27) else 0) ≤ 1 := by
      split_ifs <;> [exact nbit_le _ _; exact Nat.zero_le _]
    simpa using Nat.mul_le_mul_right (2 ^ j) this
  have prod : spread a 28 * gather p = ∑ e ∈ range 55, c e * (2 ^ 15) ^ e := by
    rw [spread_eq, gather, sum_mul_sum, sum_comm]
    simp only [c, sum_mul]
    rw [sum_comm (s := range 55)]
    refine sum_congr rfl fun j hj => ?_
    have hj := hp j (mem_range.1 hj)
    rw [← sum_filter_add_sum_filter_not (range 55) (fun e => 27 ≤ e + p j ∧ e + p j < 55),
      sum_eq_zero (s := filter (fun e => ¬ _) _), add_zero]
    · refine sum_bij (fun i _ => i + (27 - p j)) ?_ ?_ ?_ ?_
      · intro i hi; have := mem_range.1 hi; simp only [mem_filter, mem_range]; omega
      · intro i _ i' _ h; simpa using h
      · intro e he
        simp only [mem_filter, mem_range] at he
        exact ⟨e + p j - 27, mem_range.2 (by omega), by dsimp only; omega⟩
      · intro i hi
        have := mem_range.1 hi
        dsimp only
        rw [if_pos (by omega), show i + (27 - p j) + p j - 27 = i by omega, pow_add 2 (15 * _), pow_add (2 ^ 15), pow_mul 2 15]
        ring
    · intro e he; rw [if_neg (mem_filter.1 he).2]; simp
  unfold pick
  change (spread a 28 * gather p) >>> 405 &&& 2 ^ 15 - 1 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, prod, show 405 = 15 * 27 from rfl, pow_mul, digit_eq c hc (by norm_num)]
  refine sum_congr rfl fun j hj => ?_
  have hj := hp j (mem_range.1 hj)
  rw [if_pos (by omega), show 27 + p j - 27 = p j by omega]

end N46
