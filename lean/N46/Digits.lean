import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# Dot products from one digit of a big product

A vector `a 0, .., a (n-1)` of small integers is packed as `pack B n a = sum_i a i * B^i`. In the product of two packed
vectors the coefficient of `B^(n-1)` is `sum_i a i * b (n-1-i)`, which is the dot product when `b` is a palindrome. If all coefficients
are small compared with `B`, the sign of the coefficient of `B^m` can be read from the value modulo `B^(m+1)`.
-/

namespace N46

open Finset

/-- `sum_{i < n} a i * B^i`. -/
def pack (B : ℤ) (n : ℕ) (a : ℕ → ℤ) : ℤ := ∑ i ∈ range n, a i * B ^ i

/-- The coefficient of `B^k` in the product of two packed vectors. -/
def conv (n : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ range n, ∑ j ∈ range n, if i + j = k then a i * b j else 0

theorem pack_mul (B : ℤ) (n : ℕ) (a b : ℕ → ℤ) : pack B n a * pack B n b = pack B (2 * n) (conv n a b) := by
  unfold pack conv
  rw [sum_mul_sum]
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range]
  rw [if_pos (by omega), pow_add]
  ring

theorem conv_middle {n : ℕ} (a b : ℕ → ℤ) (pal : ∀ i < n, b (n - 1 - i) = b i) :
    conv n a b (n - 1) = ∑ i ∈ range n, a i * b i := by
  unfold conv
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [sum_eq_single (n - 1 - i)]
  · rw [if_pos (by omega), pal i hi]
  · intro j _ ne; exact if_neg (by omega)
  · intro h; exact absurd (mem_range.2 (by omega)) h

theorem abs_conv_le {n : ℕ} {a b : ℕ → ℤ} {K : ℤ} (ha : ∀ i < n, |a i| ≤ K) (hb : ∀ i < n, |b i| ≤ K) (k : ℕ) :
    |conv n a b k| ≤ n * (K * K) := by
  unfold conv
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have one : ∀ i ∈ range n, |∑ j ∈ range n, if i + j = k then a i * b j else 0| ≤ K * K := by
    intro i hi
    have hi := mem_range.1 hi
    have K0 : 0 ≤ K := (abs_nonneg _).trans (ha i hi)
    rw [← sum_filter]
    have : ((range n).filter fun j => i + j = k) ⊆ {k - i} := fun j hj => by
      have := (mem_filter.1 hj).2
      exact mem_singleton.2 (by omega)
    rcases subset_singleton_iff.1 this with e | e
    · rw [e]; simpa using mul_nonneg K0 K0
    · have hj : k - i < n := by
        have : k - i ∈ (range n).filter fun j => i + j = k := e ▸ mem_singleton_self _
        exact mem_range.1 (mem_filter.1 this).1
      rw [e, sum_singleton, abs_mul]
      exact mul_le_mul (ha i hi) (hb _ hj) (abs_nonneg _) K0
  refine (sum_le_sum one).trans ?_
  simp

theorem pack_sum {α : Type*} (s : Finset α) (B : ℤ) (n : ℕ) (w : α → ℤ) (a : α → ℕ → ℤ) :
    ∑ x ∈ s, w x * pack B n (a x) = pack B n fun k => ∑ x ∈ s, w x * a x k := by
  unfold pack
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

/-- `|sum_{i < m} s i * B^i| <= B^m` when all `|s i| <= B - 1`. -/
theorem abs_pack_le {B C : ℤ} (hC : C + 1 ≤ B) {s : ℕ → ℤ} (hs : ∀ i, |s i| ≤ C) (m : ℕ) :
    |pack B m s| ≤ B ^ m - 1 := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hs 0)
  have B0 : 0 < B := by omega
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have : pack B (m + 1) s = pack B m s + s m * B ^ m := by simp [pack, sum_range_succ]
    rw [this, pow_succ]
    have p : (0 : ℤ) < B ^ m := by positivity
    have h1 : |s m * B ^ m| ≤ C * B ^ m := by
      rw [abs_mul, abs_of_pos p]; exact mul_le_mul_of_nonneg_right (hs m) p.le
    have h2 := abs_add_le (pack B m s) (s m * B ^ m)
    nlinarith

/-- **Reading a sign.** If `z` is the value of a packed vector `s` modulo `B^(m+1)`, all entries at most `C` in size, and the
test holds, the entry number `m` is negative. -/
theorem entry_neg {B C z : ℤ} {n m : ℕ} (hC : C + 2 < B) (hm : m < n) {s : ℕ → ℤ} (hs : ∀ i, |s i| ≤ C)
    (hz : z ≡ pack B n s [ZMOD B ^ (m + 1)]) (test : (C + 2) * B ^ m < (z + B ^ m) % B ^ (m + 1)) : s m < 0 := by
  by_contra! h
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hs 0)
  have p : (0 : ℤ) < B ^ m := pow_pos (by omega) m
  have cut : pack B n s ≡ pack B m s + s m * B ^ m [ZMOD B ^ (m + 1)] := by
    have e : pack B n s = pack B (m + 1) s + ∑ i ∈ Ico (m + 1) n, s i * B ^ i := by
      unfold pack; rw [sum_range_add_sum_Ico _ (by omega)]
    have d : B ^ (m + 1) ∣ ∑ i ∈ Ico (m + 1) n, s i * B ^ i :=
      dvd_sum fun i hi => Dvd.dvd.mul_left (pow_dvd_pow _ (mem_Ico.1 hi).1) _
    have e2 : pack B (m + 1) s = pack B m s + s m * B ^ m := by simp [pack, sum_range_succ]
    rw [e, e2]
    simpa using (Int.ModEq.refl (pack B m s + s m * B ^ m)).add (Int.modEq_zero_iff_dvd.2 d)
  have low := abs_le.1 (abs_pack_le (by omega : C + 1 ≤ B) hs m)
  have top := (abs_le.1 (hs m)).2
  have val : (z + B ^ m) % B ^ (m + 1) = pack B m s + s m * B ^ m + B ^ m := by
    rw [show (z + B ^ m) % B ^ (m + 1) = _ from (hz.trans cut).add (Int.ModEq.refl (B ^ m))]
    refine Int.emod_eq_of_lt ?_ ?_
    · have := mul_nonneg h p.le; omega
    · rw [pow_succ]; nlinarith
  rw [val] at test
  nlinarith

end N46
