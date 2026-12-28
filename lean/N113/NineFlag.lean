import N46.Flag

/-!
# Flags on seven vertices: five roots and two tail vertices

`code G e` is the 21-bit code of the graph on `e 0, .., e 6` (roots `e 0 .. e 4`, tail `e 5, e 6`): ten bits for the roots, then eleven for the tail.
Written by `gen/nineflag.py`.
-/

namespace N113.Nine

open Finset
open N46 (tri nbit nbit_eq eq_sum_bits digit_eq)

def hi (j : ℕ) : Fin 7 := [1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6].getD j 0
def lo (j : ℕ) : Fin 7 := [0, 0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 5].getD j 0

/-- (0 1), (1 2), (2 3), (3 4), (5 6) -/
def gen : Fin 5 → Equiv.Perm (Fin 7)
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 2 3
  | 3 => Equiv.swap 3 4
  | 4 => Equiv.swap 5 6

def mv0 (c : Nat) : Nat := (Nat.lor (Nat.land c 1995553) (Nat.lor (Nat.shiftLeft (Nat.land c 33866) 1) (Nat.land (Nat.shiftRight c 1) 33866)))
def mv1 (c : Nat) : Nat := (Nat.lor (Nat.land c 1893964) (Nat.lor (Nat.shiftLeft (Nat.land c 67729) 1) (Nat.land (Nat.shiftRight c 1) 67729)))
def mv2 (c : Nat) : Nat := (Nat.lor (Nat.lor (Nat.land c 1690849) (Nat.lor (Nat.shiftLeft (Nat.land c 135424) 1) (Nat.land (Nat.shiftRight c 1) 135424))) (Nat.lor (Nat.shiftLeft (Nat.land c 6) 2) (Nat.land (Nat.shiftRight c 2) 6)))
def mv3 (c : Nat) : Nat := (Nat.lor (Nat.lor (Nat.land c 1285639) (Nat.lor (Nat.shiftLeft (Nat.land c 270336) 1) (Nat.land (Nat.shiftRight c 1) 270336))) (Nat.lor (Nat.shiftLeft (Nat.land c 56) 3) (Nat.land (Nat.shiftRight c 3) 56)))
def mv4 (c : Nat) : Nat := (Nat.lor (Nat.land c 1049599) (Nat.lor (Nat.shiftLeft (Nat.land c 31744) 5) (Nat.land (Nat.shiftRight c 5) 31744)))

def mv : Fin 5 → Nat → Nat
  | 0 => mv0
  | 1 => mv1
  | 2 => mv2
  | 3 => mv3
  | 4 => mv4

theorem mv_bit (k : Fin 5) (c : ℕ) :
    ∀ j < 21, (mv k c).testBit j = c.testBit (tri (gen k (hi j)) (gen k (lo j))) := by
  intro j hj
  rw [Bool.eq_iff_iff]
  fin_cases k <;> interval_cases j <;>
    simp (decide := true) [mv, mv0, mv1, mv2, mv3, mv4, gen, hi, lo, tri, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Equiv.swap_apply_def]

variable {V : Type*}

open scoped Classical in
noncomputable def code (G : SimpleGraph V) (e : Fin 7 → V) : ℕ :=
  ∑ j ∈ range 21, (if G.Adj (e (hi j)) (e (lo j)) then 1 else 0) * 2 ^ j

theorem code_lt (G : SimpleGraph V) (e : Fin 7 → V) : code G e < 2 ^ 21 := by
  classical
  refine lt_of_le_of_lt (sum_le_sum (g := fun j => 2 ^ j) fun j _ => ?_) (by decide)
  split_ifs <;> simp

open scoped Classical in
theorem nbit_code (G : SimpleGraph V) (e : Fin 7 → V) {j : ℕ} (hj : j < 21) :
    nbit (code G e) j = if G.Adj (e (hi j)) (e (lo j)) then 1 else 0 := by
  rw [nbit_eq]
  exact digit_eq (D := 2) (fun j => if G.Adj (e (hi j)) (e (lo j)) then 1 else 0) (fun j => by dsimp only; split_ifs <;> omega) hj

theorem tri_spec : ∀ a b : Fin 7, a ≠ b →
    tri a b < 21 ∧ ((hi (tri a b) = a ∧ lo (tri a b) = b) ∨ (hi (tri a b) = b ∧ lo (tri a b) = a)) := by decide +kernel

theorem hi_ne_lo : ∀ j < 21, hi j ≠ lo j := by decide +kernel

open scoped Classical in
theorem nbit_code_tri (G : SimpleGraph V) (e : Fin 7 → V) {a b : Fin 7} (h : a ≠ b) :
    nbit (code G e) (tri a b) = if G.Adj (e a) (e b) then 1 else 0 := by
  obtain ⟨lt, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := tri_spec a b h
  · rw [nbit_code G e lt, h1, h2]
  · rw [nbit_code G e lt, h1, h2]; simp only [G.adj_comm]

/-- Reordering the vertices by a generator is `mv` on the code. -/
theorem code_gen (G : SimpleGraph V) (e : Fin 7 → V) (k : Fin 5) :
    code G (e ∘ gen k) = mv k (code G e) % 2 ^ 21 := by
  classical
  rw [← eq_sum_bits (Nat.mod_lt (mv k (code G e)) (by norm_num : 0 < 2 ^ 21)), code]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  congr 1
  have : nbit (mv k (code G e) % 2 ^ 21) j = nbit (mv k (code G e)) j := by
    unfold nbit; rw [Nat.testBit_mod_two_pow]; simp [hj]
  rw [this, nbit, mv_bit k _ j hj]
  exact (nbit_code_tri G e ((gen k).injective.ne (hi_ne_lo j hj))).symm

/-- A function of codes that the five moves do not change does not depend on the order of the roots nor on that of the tail. -/
theorem order_of_inv {α : Type*} {f : ℕ → α} (inv : ∀ c < 2 ^ 21, ∀ k, f (mv k c % 2 ^ 21) = f c) (G : SimpleGraph V) (w : List (Fin 5))
    (e : Fin 7 → V) : f (code G (e ∘ (w.map gen).prod)) = f (code G e) := by
  induction w generalizing e with
  | nil => rfl
  | cons k w ih =>
    have : e ∘ ((k :: w).map gen).prod = (e ∘ gen k) ∘ (w.map gen).prod := by
      rw [List.map_cons, List.prod_cons]; rfl
    rw [this, ih, code_gen, inv _ (code_lt G e)]

end N113.Nine
