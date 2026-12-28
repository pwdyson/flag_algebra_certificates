import N46.Pick

/-!
# One multiplication picks twenty-one bits

As `N46.Pick`, for a graph on nine vertices (36 pairs) and a flag of seven vertices (21 pairs): `spread a 36` has bit `i` of `a` as digit `i` to the
base `2^21`; multiplied by `gather p` its digit number 35 is `sum_j (bit (p j) of a) * 2^j`.
-/

namespace N113.Nine

open Finset
open N46 (nbit nbit_le land_shift_one digit_eq)

def spread (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a n) 1) (Nat.mul 21 n)) (spread a n)

def pick (s g : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.mul s g) 735) 2097151

theorem spread_eq (a n : ℕ) : spread a n = ∑ i ∈ range n, nbit a i * (2 ^ 21) ^ i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spread, ih, sum_range_succ, land_shift_one, add_comm]
    change nbit a n <<< (21 * n) + _ = _
    rw [Nat.shiftLeft_eq, pow_mul]

/-- The multiplier for the places `p 0, .., p 20`. -/
def gather (p : ℕ → ℕ) : ℕ := ∑ j ∈ range 21, 2 ^ (21 * (35 - p j) + j)

theorem pick_eq (a : ℕ) (p : ℕ → ℕ) (hp : ∀ j < 21, p j < 36) :
    pick (spread a 36) (gather p) = ∑ j ∈ range 21, nbit a (p j) * 2 ^ j := by
  let c : ℕ → ℕ := fun e => ∑ j ∈ range 21, (if 35 ≤ e + p j ∧ e + p j < 71 then nbit a (e + p j - 35) else 0) * 2 ^ j
  have hc : ∀ e, c e < 2 ^ 21 := fun e => by
    refine lt_of_le_of_lt (sum_le_sum (g := fun j => 2 ^ j) fun j _ => ?_) (by decide)
    have : (if 35 ≤ e + p j ∧ e + p j < 71 then nbit a (e + p j - 35) else 0) ≤ 1 := by
      split_ifs <;> [exact nbit_le _ _; exact Nat.zero_le _]
    simpa using Nat.mul_le_mul_right (2 ^ j) this
  have prod : spread a 36 * gather p = ∑ e ∈ range 71, c e * (2 ^ 21) ^ e := by
    rw [spread_eq, gather, sum_mul_sum, sum_comm]
    simp only [c, sum_mul]
    rw [sum_comm (s := range 71)]
    refine sum_congr rfl fun j hj => ?_
    have hj := hp j (mem_range.1 hj)
    rw [← sum_filter_add_sum_filter_not (range 71) (fun e => 35 ≤ e + p j ∧ e + p j < 71),
      sum_eq_zero (s := filter (fun e => ¬ _) _), add_zero]
    · refine sum_bij (fun i _ => i + (35 - p j)) ?_ ?_ ?_ ?_
      · intro i hi; have := mem_range.1 hi; simp only [mem_filter, mem_range]; omega
      · intro i _ i' _ h; simpa using h
      · intro e he
        simp only [mem_filter, mem_range] at he
        exact ⟨e + p j - 35, mem_range.2 (by omega), by dsimp only; omega⟩
      · intro i hi
        have := mem_range.1 hi
        dsimp only
        rw [if_pos (by omega), show i + (35 - p j) + p j - 35 = i by omega, pow_add 2 (21 * _), pow_add (2 ^ 21), pow_mul 2 21]
        ring
    · intro e he; rw [if_neg (mem_filter.1 he).2]; simp
  unfold pick
  change (spread a 36 * gather p) >>> 735 &&& 2 ^ 21 - 1 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, prod, show 735 = 21 * 35 from rfl, pow_mul, digit_eq c hc (by norm_num)]
  refine sum_congr rfl fun j hj => ?_
  have hj := hp j (mem_range.1 hj)
  rw [if_pos (by omega), show 35 + p j - 35 = p j by omega]

end N113.Nine
