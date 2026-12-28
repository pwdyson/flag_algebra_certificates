import RegularCert.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# A graph on 16 vertices without a regular induced subgraph on five or more vertices

The path on four vertices with a path on four vertices in place of every vertex; all 65,536 vertex sets are checked by the kernel.
-/

namespace N113.FiveLower

open Finset

/-- Rows of 16 bits: bit `16 x + y` says whether `x` and `y` are adjacent. -/
def R : Nat := 35733922853693476270762366559068522299386872293026151833604211085465886195954

def G : SimpleGraph (Fin 16) where
  Adj x y := R.testBit (16 * x + y) = true
  symm := by
    have : ∀ x y : Fin 16, R.testBit (16 * x + y) = true → R.testBit (16 * y + x) = true := by decide +kernel
    exact fun x y h => this x y h
  loopless := ⟨by
    have : ∀ x : Fin 16, ¬ R.testBit (16 * x + x) = true := by decide +kernel
    exact this⟩

/-- The number of ones among the bits below `k`. -/
def cnt (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.add (Nat.land (Nat.shiftRight n k) 1) (cnt n k)

def row (x : Nat) : Nat := Nat.land (Nat.shiftRight R (Nat.mul 16 x)) 65535

/-- Two members of the set `m` below `k` have different degrees in it, or one has a degree other than `d` (99: none seen yet). -/
def scan (m : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, d => bif Nat.beq (Nat.land (Nat.shiftRight m k) 1) 0 then scan m k d
      else bif Nat.beq d 99 then scan m k (cnt (Nat.land m (row k)) 16)
      else bif Nat.beq (cnt (Nat.land m (row k)) 16) d then scan m k d else true

def ok (m : Nat) : Bool := Nat.ble (cnt m 16) 4 || scan m 16 99

def okFrom (s : Nat) : Nat → Bool
  | 0 => true
  | n+1 => ok (Nat.add s n) && okFrom s n

theorem okFrom_spec {s n : ℕ} (h : okFrom s n = true) : ∀ m, s ≤ m → m < s + n → ok m = true := by
  induction n with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    rw [okFrom, Bool.and_eq_true] at h
    intro m h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show m < Nat.succ (s + n) from h2) with hm | rfl
    · exact ih h.2 m h1 hm
    · exact h.1

theorem bit_eq (n k : ℕ) : Nat.land (Nat.shiftRight n k) 1 = if n.testBit k then 1 else 0 := by
  change (n >>> k) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (n / 2 ^ k)
  rcases this with h | h <;> simp [h]

theorem cnt_eq (n k : ℕ) : cnt n k = ∑ i ∈ range k, if n.testBit i then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cnt, bit_eq, ih, sum_range_succ, Nat.add_eq, add_comm]

/-- The set with the mask `m`. -/
def St (m : ℕ) : Finset (Fin 16) := univ.filter fun i => m.testBit i = true

theorem cnt_card (m : ℕ) : cnt m 16 = (St m).card := by
  rw [cnt_eq, St, card_filter, Finset.sum_range]

theorem deg_eq (m : ℕ) (x : Fin 16) [DecidablePred (G.Adj x)] : cnt (Nat.land m (row x)) 16 = ((St m).filter (G.Adj x)).card := by
  rw [cnt_card]
  refine congrArg card (ext fun y => ?_)
  have t : (Nat.land m (row x)).testBit y = (m.testBit y && R.testBit (16 * x + y)) := by
    change (m &&& ((R >>> (16 * (x : ℕ))) &&& 65535)).testBit y = _
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, show 65535 = 2 ^ 16 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    simp
  rw [mem_filter, St, St, mem_filter, mem_filter, t, Bool.and_eq_true]
  exact ⟨fun h => ⟨⟨mem_univ y, h.2.1⟩, h.2.2⟩, fun h => ⟨mem_univ y, h.1.2, h.2⟩⟩

theorem scan_spec {m c : ℕ} (reg : ∀ x : Fin 16, x ∈ St m → cnt (Nat.land m (row x)) 16 = c) :
    ∀ k ≤ 16, ∀ d, d = 99 ∨ d = c → scan m k d = false := by
  intro k
  induction k with
  | zero => intro _ d _; rfl
  | succ k ih =>
    intro hk d hd
    rw [scan, bit_eq]
    by_cases b : m.testBit k = true
    · have r := reg ⟨k, by omega⟩ (by simp [St, b])
      simp only at r
      rw [r, if_pos b]
      change (bif false then _ else _) = _
      rw [cond_false]
      rcases hd with rfl | rfl
      · exact ih (by omega) c (.inr rfl)
      · by_cases q : Nat.beq d 99 = true
        · rw [q, cond_true]; exact ih (by omega) d (.inr rfl)
        · rw [Bool.not_eq_true] at q
          rw [q, cond_false, Nat.beq_refl, cond_true]; exact ih (by omega) d (.inr rfl)
    · rw [if_neg b]; exact ih (by omega) d hd

set_option maxRecDepth 100000

theorem part0 : okFrom 0 4096 = true := by decide +kernel
theorem part1 : okFrom 4096 4096 = true := by decide +kernel
theorem part2 : okFrom 8192 4096 = true := by decide +kernel
theorem part3 : okFrom 12288 4096 = true := by decide +kernel
theorem part4 : okFrom 16384 4096 = true := by decide +kernel
theorem part5 : okFrom 20480 4096 = true := by decide +kernel
theorem part6 : okFrom 24576 4096 = true := by decide +kernel
theorem part7 : okFrom 28672 4096 = true := by decide +kernel
theorem part8 : okFrom 32768 4096 = true := by decide +kernel
theorem part9 : okFrom 36864 4096 = true := by decide +kernel
theorem part10 : okFrom 40960 4096 = true := by decide +kernel
theorem part11 : okFrom 45056 4096 = true := by decide +kernel
theorem part12 : okFrom 49152 4096 = true := by decide +kernel
theorem part13 : okFrom 53248 4096 = true := by decide +kernel
theorem part14 : okFrom 57344 4096 = true := by decide +kernel
theorem part15 : okFrom 61440 4096 = true := by decide +kernel

theorem all_ok (m : ℕ) (h : m < 65536) : ok m = true := by
  have := h
  obtain q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q : m / 4096 = 0 ∨ m / 4096 = 1 ∨ m / 4096 = 2 ∨ m / 4096 = 3 ∨ m / 4096 = 4 ∨
      m / 4096 = 5 ∨ m / 4096 = 6 ∨ m / 4096 = 7 ∨ m / 4096 = 8 ∨ m / 4096 = 9 ∨ m / 4096 = 10 ∨ m / 4096 = 11 ∨ m / 4096 = 12 ∨ m / 4096 = 13 ∨
      m / 4096 = 14 ∨ m / 4096 = 15 := by omega
  · exact okFrom_spec part0 m (by omega) (by omega)
  · exact okFrom_spec part1 m (by omega) (by omega)
  · exact okFrom_spec part2 m (by omega) (by omega)
  · exact okFrom_spec part3 m (by omega) (by omega)
  · exact okFrom_spec part4 m (by omega) (by omega)
  · exact okFrom_spec part5 m (by omega) (by omega)
  · exact okFrom_spec part6 m (by omega) (by omega)
  · exact okFrom_spec part7 m (by omega) (by omega)
  · exact okFrom_spec part8 m (by omega) (by omega)
  · exact okFrom_spec part9 m (by omega) (by omega)
  · exact okFrom_spec part10 m (by omega) (by omega)
  · exact okFrom_spec part11 m (by omega) (by omega)
  · exact okFrom_spec part12 m (by omega) (by omega)
  · exact okFrom_spec part13 m (by omega) (by omega)
  · exact okFrom_spec part14 m (by omega) (by omega)
  · exact okFrom_spec part15 m (by omega) (by omega)

/-- **There is a graph on 16 vertices without a regular induced subgraph on five or more vertices.** -/
theorem no_reg : ¬ RegularCert.HasRegGE G 5 := by
  classical
  rintro ⟨S, c5, d, hd⟩
  obtain ⟨m, lt, rfl⟩ : ∃ m < 2 ^ 16, St m = S := by
    refine ⟨Nat.ofBits fun i : Fin 16 => decide (i ∈ S), Nat.ofBits_lt_two_pow _, ?_⟩
    ext i
    simp [St, Nat.testBit_ofBits_lt]
  have o := all_ok m (by omega)
  rw [ok, Bool.or_eq_true] at o
  rcases o with o | o
  · have := Nat.le_of_ble_eq_true o
    rw [cnt_card] at this; omega
  · rw [scan_spec (c := d) (fun x hx => (deg_eq m x).trans (by convert hd x hx)) 16 le_rfl 99 (.inl rfl)] at o
    exact absurd o (by simp)

end N113.FiveLower

#print axioms N113.FiveLower.no_reg
