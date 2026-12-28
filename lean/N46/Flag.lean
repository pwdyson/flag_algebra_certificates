import N46.VecChecks
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Flags: four roots and two tail vertices

`code G e` is the 15-bit code of the graph on `e 0, .., e 5` (roots `e 0 .. e 3`, tail `e 4, e 5`). The vector of a code does not depend
on the order of the roots nor on that of the tail (checked for four transpositions that generate these orders), so it defines a
vector `F G R P` for every 4-set `R` and 2-set `P`.
-/

namespace N46

open Finset

def hi (j : ℕ) : Fin 6 := [1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5].getD j 0
def lo (j : ℕ) : Fin 6 := [0, 0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 3, 4].getD j 0

/-- The place of the pair `{i, j}` in a code. -/
def tri (i j : ℕ) : ℕ := if j < i then i * (i - 1) / 2 + j else j * (j - 1) / 2 + i

/-- The words in the generators `s 0, .., s 3` for the 48 orders. -/
def words : List (List (Fin 4)) := [[], [0], [1], [2], [3], [0, 1], [0, 2], [0, 3], [1, 0], [1, 2], [1, 3], [2, 1], [2, 3], [0, 1, 0], [0, 1, 2], [0, 1, 3], [0, 2, 1], [0, 2, 3], [1, 0, 2], [1, 0, 3], [1, 2, 1], [1, 2, 3], [2, 1, 0], [2, 1, 3], [0, 1, 0, 2], [0, 1, 0, 3], [0, 1, 2, 1], [0, 1, 2, 3], [0, 2, 1, 0], [0, 2, 1, 3], [1, 0, 2, 1], [1, 0, 2, 3], [1, 2, 1, 0], [1, 2, 1, 3], [2, 1, 0, 3], [0, 1, 0, 2, 1], [0, 1, 0, 2, 3], [0, 1, 2, 1, 0], [0, 1, 2, 1, 3], [0, 2, 1, 0, 3], [1, 0, 2, 1, 0], [1, 0, 2, 1, 3], [1, 2, 1, 0, 3], [0, 1, 0, 2, 1, 0], [0, 1, 0, 2, 1, 3], [0, 1, 2, 1, 0, 3], [1, 0, 2, 1, 0, 3], [0, 1, 0, 2, 1, 0, 3]]

/-- (0 1), (1 2), (2 3), (4 5) -/
def gen : Fin 4 → Equiv.Perm (Fin 6)
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 2 3
  | 3 => Equiv.swap 4 5

theorem words_all : ∀ p : Equiv.Perm (Fin 6), (∀ i, (p i).val < 4 ↔ i.val < 4) → ∃ w ∈ words, p = (w.map gen).prod := by
  decide +kernel

/-! ## The four transpositions on codes -/

def mv0 (c : Nat) : Nat := Nat.lor (Nat.land c 29473) (Nat.lor (Nat.shiftLeft (Nat.land c 1098) 1) (Nat.land (Nat.shiftRight c 1) 1098))
def mv1 (c : Nat) : Nat := Nat.lor (Nat.land c 26188) (Nat.lor (Nat.shiftLeft (Nat.land c 2193) 1) (Nat.land (Nat.shiftRight c 1) 2193))
def mv2 (c : Nat) : Nat := Nat.lor (Nat.land c 19681)
  (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.land c 6) 2) (Nat.land (Nat.shiftRight c 2) 6))
    (Nat.lor (Nat.shiftLeft (Nat.land c 4352) 1) (Nat.land (Nat.shiftRight c 1) 4352)))
def mv3 (c : Nat) : Nat := Nat.lor (Nat.land c 16447) (Nat.lor (Nat.shiftLeft (Nat.land c 960) 4) (Nat.land (Nat.shiftRight c 4) 960))

def mv : Fin 4 → Nat → Nat
  | 0 => mv0
  | 1 => mv1
  | 2 => mv2
  | 3 => mv3

/-- `c` with its last fifteen bits only, and the same label and table. -/
def same (c d : Nat) : Bool :=
  force (Nat.land d 32767) fun d => Nat.beq (label d) (label c) && Nat.beq (vecs.get (Nat.land d 63)) (vecs.get (Nat.land c 63))

def invFrom (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (Nat.add start n) (fun c => same c (mv0 c) && (same c (mv1 c) && (same c (mv2 c) && same c (mv3 c)))) && invFrom start n

theorem same_spec {c d : ℕ} (h : same c d = true) : vecN (d % 2 ^ 15) = vecN c := by
  rw [same, force_eq, Bool.and_eq_true] at h
  have e : Nat.land d 32767 = d % 2 ^ 15 := Nat.and_two_pow_sub_one_eq_mod d 15
  rw [e] at h
  unfold vecN
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

theorem invFrom_spec {s n : ℕ} (h : invFrom s n = true) :
    ∀ c, s ≤ c → c < s + n → ∀ k, vecN (mv k c % 2 ^ 15) = vecN c := by
  induction n with
  | zero => intro c h1 h2; omega
  | succ n ih =>
    rw [invFrom, force_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    intro c h1 h2 k
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show c < Nat.succ (s + n) from h2) with hc | rfl
    · exact ih h.2 c h1 hc k
    · fin_cases k
      · exact same_spec h.1.1
      · exact same_spec h.1.2.1
      · exact same_spec h.1.2.2.1
      · exact same_spec h.1.2.2.2

theorem mv_bit (k : Fin 4) (c : ℕ) :
    ∀ j < 15, (mv k c).testBit j = c.testBit (tri (gen k (hi j)) (gen k (lo j))) := by
  intro j hj
  rw [Bool.eq_iff_iff]
  fin_cases k <;> interval_cases j <;>
    simp (decide := true) [mv, mv0, mv1, mv2, mv3, gen, hi, lo, tri, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Equiv.swap_apply_def]

/-! ## Codes of graphs -/

variable {V : Type*}

open scoped Classical in
noncomputable def code (G : SimpleGraph V) (e : Fin 6 → V) : ℕ :=
  ∑ j ∈ range 15, (if G.Adj (e (hi j)) (e (lo j)) then 1 else 0) * 2 ^ j

theorem code_lt (G : SimpleGraph V) (e : Fin 6 → V) : code G e < 2 ^ 15 := by
  classical
  refine lt_of_le_of_lt (sum_le_sum (g := fun j => 2 ^ j) fun j _ => ?_) (by decide)
  split_ifs <;> simp

theorem nbit_eq (a j : ℕ) : nbit a j = a / 2 ^ j % 2 := by
  rw [← land_shift_one]
  change (a >>> j) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

theorem eq_sum_bits {a n : ℕ} (h : a < 2 ^ n) : ∑ j ∈ range n, nbit a j * 2 ^ j = a := by
  have := sum_digits a n 2
  rw [Nat.div_eq_of_lt h, zero_mul, add_zero] at this
  simpa only [nbit_eq] using this

open scoped Classical in
theorem nbit_code (G : SimpleGraph V) (e : Fin 6 → V) {j : ℕ} (hj : j < 15) :
    nbit (code G e) j = if G.Adj (e (hi j)) (e (lo j)) then 1 else 0 := by
  rw [nbit_eq]
  exact digit_eq (D := 2) (fun j => if G.Adj (e (hi j)) (e (lo j)) then 1 else 0) (fun j => by dsimp only; split_ifs <;> omega) hj

theorem tri_spec : ∀ a b : Fin 6, a ≠ b →
    tri a b < 15 ∧ ((hi (tri a b) = a ∧ lo (tri a b) = b) ∨ (hi (tri a b) = b ∧ lo (tri a b) = a)) := by decide +kernel

theorem hi_ne_lo : ∀ j < 15, hi j ≠ lo j := by decide +kernel

open scoped Classical in
theorem nbit_code_tri (G : SimpleGraph V) (e : Fin 6 → V) {a b : Fin 6} (h : a ≠ b) :
    nbit (code G e) (tri a b) = if G.Adj (e a) (e b) then 1 else 0 := by
  obtain ⟨lt, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := tri_spec a b h
  · rw [nbit_code G e lt, h1, h2]
  · rw [nbit_code G e lt, h1, h2]; simp only [G.adj_comm]

/-- Reordering the vertices by a generator is `mv` on the code. -/
theorem code_gen (G : SimpleGraph V) (e : Fin 6 → V) (k : Fin 4) :
    code G (e ∘ gen k) = mv k (code G e) % 2 ^ 15 := by
  classical
  rw [← eq_sum_bits (Nat.mod_lt (mv k (code G e)) (by norm_num : 0 < 2 ^ 15)), code]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  congr 1
  have : nbit (mv k (code G e) % 2 ^ 15) j = nbit (mv k (code G e)) j := by
    unfold nbit; rw [Nat.testBit_mod_two_pow]; simp [hj]
  rw [this, nbit, mv_bit k _ j hj]
  exact (nbit_code_tri G e ((gen k).injective.ne (hi_ne_lo j hj))).symm

/-- The kernel check of `InvChecks.lean`. -/
def Inv : Prop := ∀ c < 2 ^ 15, ∀ k, vecN (mv k c % 2 ^ 15) = vecN c

theorem vecN_order (inv : Inv) (G : SimpleGraph V) (p : Equiv.Perm (Fin 6)) (hp : ∀ i, (p i).val < 4 ↔ i.val < 4)
    (e : Fin 6 → V) : vecN (code G (e ∘ p)) = vecN (code G e) := by
  obtain ⟨w, -, rfl⟩ := words_all p hp
  clear hp
  induction w generalizing e with
  | nil => rfl
  | cons k w ih =>
    have : e ∘ ((k :: w).map gen).prod = (e ∘ gen k) ∘ (w.map gen).prod := by
      rw [List.map_cons, List.prod_cons]; rfl
    rw [this, ih, code_gen, inv _ (code_lt G e)]

/-! ## The vector of a root set and a tail -/

/-- `e` lists the root set `R` and the tail `P`. -/
structure Lists (e : Fin 6 → V) (R P : Finset V) : Prop where
  inj : Function.Injective e
  root : ∀ x, x ∈ R ↔ ∃ i : Fin 6, i.val < 4 ∧ e i = x
  tail : ∀ x, x ∈ P ↔ ∃ i : Fin 6, ¬ i.val < 4 ∧ e i = x

theorem Lists.vecN_eq (inv : Inv) (G : SimpleGraph V) {e e' : Fin 6 → V} {R P : Finset V} (h : Lists e R P)
    (h' : Lists e' R P) : vecN (code G e') = vecN (code G e) := by
  have ex : ∀ i, ∃ j, e j = e' i ∧ (j.val < 4 ↔ i.val < 4) := fun i => by
    by_cases hi : i.val < 4
    · obtain ⟨j, hj, e1⟩ := (h.root _).1 ((h'.root _).2 ⟨i, hi, rfl⟩)
      exact ⟨j, e1, by simp [hi, hj]⟩
    · obtain ⟨j, hj, e1⟩ := (h.tail _).1 ((h'.tail _).2 ⟨i, hi, rfl⟩)
      exact ⟨j, e1, by simp [hi, hj]⟩
  choose p h1 h2 using ex
  have pinj : Function.Injective p := fun a b hab => h'.inj (by rw [← h1 a, ← h1 b, hab])
  let q : Equiv.Perm (Fin 6) := Equiv.ofBijective p (Finite.injective_iff_bijective.1 pinj)
  have : e' = e ∘ q := funext fun i => (h1 i).symm
  rw [this]
  exact vecN_order inv G q h2 e

open scoped Classical in
/-- The vector of `R` and `P` in `G`. -/
noncomputable def F (G : SimpleGraph V) (R P : Finset V) (i : Fin 48) : ℤ :=
  if h : ∃ e : Fin 6 → V, Lists e R P then entry (vecN (code G h.choose)) i else 0

theorem F_eq (inv : Inv) (G : SimpleGraph V) {e : Fin 6 → V} {R P : Finset V} (h : Lists e R P) (i : Fin 48) :
    F G R P i = entry (vecN (code G e)) i := by
  have ex : ∃ e : Fin 6 → V, Lists e R P := ⟨e, h⟩
  rw [F, dif_pos ex, h.vecN_eq inv G ex.choose_spec]

end N46
