import N46.Pick
import N46.Digits

/-!
# The packed vectors

Every entry of the tables `vec0, .., vec10` is a vector of 48 integers of size at most `2^18` that reads the same from both ends, packed to
the base `2^64` modulo `2^3072`. `okVec` checks this in the kernel.
-/

namespace N46

open Finset

/-- `2^18` in every digit. -/
def bias : Nat := Nat.mul (Nat.div (Nat.sub (Nat.pow 2 3072) 1) (Nat.sub (Nat.pow 2 64) 1)) 262144

def shifted (x : Nat) : Nat := Nat.land (Nat.add x bias) (Nat.sub (Nat.pow 2 3072) 1)
def digit (w i : Nat) : Nat := Nat.land (Nat.shiftRight w (Nat.mul 64 i)) (Nat.sub (Nat.pow 2 64) 1)

/-- Digits `0, .., n-1` are at most `2^19` and equal to their mirror images. -/
def okDigits (w : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (digit w n) (fun d => Nat.ble d 524288 && Nat.beq d (digit w (Nat.sub 47 n))) && okDigits w n

def okVec (x : Nat) : Bool := force (shifted x) fun w => okDigits w 48

def okTable (t : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (vecAt t n) (fun x => okVec x) && okTable t n

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

theorem okDigits_spec {w n : Nat} (h : okDigits w n = true) :
    ∀ i < n, digit w i ≤ 524288 ∧ digit w i = digit w (47 - i) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [okDigits, force_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2⟩

theorem okTable_spec {t n : Nat} (h : okTable t n = true) : ∀ l < n, okVec (vecAt t l) = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [okTable, force_eq, Bool.and_eq_true] at h
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · exact ih h.2 l hl
    · exact h.1

/-- The integer vector that a packed number stands for. -/
def entry (x : ℕ) (i : ℕ) : ℤ := (digit (shifted x) i : ℤ) - 262144

theorem digit_div (w i : ℕ) : digit w i = w / (2 ^ 64) ^ i % 2 ^ 64 := by
  unfold digit
  change (w >>> (64 * i)) &&& (2 ^ 64 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

theorem sum_digits (w n D : ℕ) : ∑ i ∈ range n, w / D ^ i % D * D ^ i + w / D ^ n * D ^ n = w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc]
    have : w / D ^ n % D * D ^ n + w / D ^ (n + 1) * D ^ (n + 1) = w / D ^ n * D ^ n := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      have := Nat.mod_add_div (w / D ^ n) D
      calc _ = (w / D ^ n % D + D * (w / D ^ n / D)) * D ^ n := by ring
        _ = _ := by rw [this]
    rw [this, ih]

theorem land_pred (a n : ℕ) : Nat.land a (Nat.sub (Nat.pow 2 n) 1) = a % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod a n

theorem land_pred_pow (y n k m : ℕ) (h : n = k * m) :
    Nat.land y (Nat.sub (Nat.pow 2 n) 1) = y % (2 ^ k) ^ m := by
  subst h; rw [land_pred, pow_mul]

theorem shifted_eq (x : ℕ) : shifted x = (x + bias) % (2 ^ 64) ^ 48 := by
  have h := land_pred_pow (Nat.add x bias) 3072 64 48 (by norm_num)
  unfold shifted
  rw [h]
  rfl

set_option exponentiation.threshold 4000 in
theorem bias_eq : (bias : ℤ) = ∑ i ∈ range 48, 262144 * ((2 : ℤ) ^ 64) ^ i := by decide +kernel

/-- What `okVec` gives. -/
theorem entry_spec {x : ℕ} (h : okVec x = true) :
    (∀ i < 48, |entry x i| ≤ 2 ^ 18) ∧ (∀ i < 48, entry x (48 - 1 - i) = entry x i) ∧
      (x : ℤ) ≡ pack (2 ^ 64) 48 (entry x) [ZMOD (2 ^ 64) ^ (47 + 1)] := by
  rw [okVec, force_eq] at h
  have d := okDigits_spec h
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · have := (d i hi).1
    unfold entry
    rw [abs_le]
    constructor <;> [skip; norm_num] <;> omega
  · unfold entry; rw [(d i hi).2]
  · have p : (0 : ℕ) < (2 ^ 64) ^ 48 := by positivity
    have s := sum_digits (shifted x) 48 (2 ^ 64)
    rw [Nat.div_eq_of_lt (by rw [shifted_eq]; exact Nat.mod_lt _ p), zero_mul, add_zero] at s
    have e : pack (2 ^ 64) 48 (entry x) = (shifted x : ℤ) - bias := by
      rw [bias_eq, ← s]
      simp only [pack, entry, digit_div, sub_mul, sum_sub_distrib]
      push_cast
      rfl
    rw [e, shifted_eq]
    have m : (((x + bias) % (2 ^ 64) ^ 48 : ℕ) : ℤ) ≡ (x : ℤ) + bias [ZMOD (2 ^ 64) ^ (47 + 1)] := by
      rw [Int.natCast_mod]
      push_cast
      exact Int.mod_modEq _ _
    have := m.symm.sub (Int.ModEq.refl (bias : ℤ))
    rwa [add_sub_cancel_right] at this

def Tree.All (p : Nat → Prop) : Tree → Prop
  | .leaf v => p v
  | .node a b => a.All p ∧ b.All p

theorem Tree.All.get {p : Nat → Prop} {t : Tree} (h : t.All p) (i : Nat) : p (t.get i) := by
  induction t generalizing i with
  | leaf v => exact h
  | node a b iha ihb =>
    rw [Tree.get]
    cases Nat.beq (Nat.land i 1) 0
    · exact ihb h.2 _
    · exact iha h.1 _

/-- The packed vector of a flag code. -/
def vecN (c : ℕ) : ℕ := vecAt (vecs.get (Nat.land c 63)) (label c)

end N46
