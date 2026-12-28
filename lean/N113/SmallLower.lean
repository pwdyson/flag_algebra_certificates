import RegularCert.Defs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Lower-bound graphs of the small cases

A graph on `n` vertices given by a number `R`; the kernel goes through all `2 ^ n` vertex sets and finds no regular set that `allow` counts.
-/

namespace N113.SmallLower

open Finset

/-- The number of ones among the bits below `k`. -/
def cnt (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.add (Nat.land (Nat.shiftRight m k) 1) (cnt m k)

/-- Row `x` of `R`: bit `y` says whether `x` and `y` are adjacent. -/
def row (n R x : Nat) : Nat := Nat.land (Nat.shiftRight R (Nat.mul n x)) (Nat.sub (Nat.pow 2 n) 1)

/-- The common degree of the members of `m` below `k` (99: no member yet, 100: not regular). -/
def scan (n R m : Nat) : Nat → Nat → Nat
  | 0, d => d
  | k+1, d => bif Nat.beq (Nat.land (Nat.shiftRight m k) 1) 0 then scan n R m k d
      else bif Nat.beq d 99 then scan n R m k (cnt (Nat.land m (row n R k)) n)
      else bif Nat.beq (cnt (Nat.land m (row n R k)) n) d then scan n R m k d else 100

def ok (allow : Nat → Nat → Bool) (n R m : Nat) : Bool :=
  Nat.ble 99 (scan n R m n 99) || !(allow (cnt m n) (scan n R m n 99))

def okFrom (allow : Nat → Nat → Bool) (n R s : Nat) : Nat → Bool
  | 0 => true
  | k+1 => ok allow n R (Nat.add s k) && okFrom allow n R s k

/-- All blocks of 1,024 sets below `b`. -/
def okBlocks (allow : Nat → Nat → Bool) (n R : Nat) : Nat → Bool
  | 0 => true
  | b+1 => okFrom allow n R (Nat.mul 1024 b) 1024 && okBlocks allow n R b

variable {allow : ℕ → ℕ → Bool} {n R : ℕ}

theorem okFrom_spec {s k : ℕ} (h : okFrom allow n R s k = true) : ∀ m, s ≤ m → m < s + k → ok allow n R m = true := by
  induction k with
  | zero => intro m h1 h2; omega
  | succ k ih =>
    rw [okFrom, Bool.and_eq_true] at h
    intro m h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show m < Nat.succ (s + k) from h2) with hm | rfl
    · exact ih h.2 m h1 hm
    · exact h.1

theorem okBlocks_spec {b : ℕ} (h : okBlocks allow n R b = true) : ∀ m < 1024 * b, ok allow n R m = true := by
  induction b with
  | zero => intro m h1; omega
  | succ b ih =>
    rw [okBlocks, Bool.and_eq_true] at h
    intro m h1
    by_cases q : m < 1024 * b
    · exact ih h.2 m q
    · exact okFrom_spec h.1 m (by simpa using Nat.le_of_not_lt q) (by simp only [Nat.mul_eq]; omega)

theorem bit_eq (n k : ℕ) : Nat.land (Nat.shiftRight n k) 1 = if n.testBit k then 1 else 0 := by
  change (n >>> k) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (n / 2 ^ k)
  rcases this with h | h <;> simp [h]

theorem cnt_eq (m k : ℕ) : cnt m k = ∑ i ∈ range k, if m.testBit i then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cnt, bit_eq, ih, sum_range_succ, Nat.add_eq, add_comm]

/-- The set with the mask `m`. -/
def St (n m : ℕ) : Finset (Fin n) := univ.filter fun i => m.testBit i = true

theorem cnt_card (m : ℕ) : cnt m n = (St n m).card := by
  rw [cnt_eq, St, card_filter, Finset.sum_range]

theorem deg_eq (G : SimpleGraph (Fin n)) (adj : ∀ x y : Fin n, G.Adj x y ↔ R.testBit (n * x + y) = true) (m : ℕ) (x : Fin n) [DecidablePred (G.Adj x)] :
    cnt (Nat.land m (row n R x)) n = ((St n m).filter (G.Adj x)).card := by
  rw [cnt_card]
  refine congrArg card (ext fun y => ?_)
  have t : (Nat.land m (row n R x)).testBit y = (m.testBit y && R.testBit (n * x + y)) := by
    change (m &&& ((R >>> (n * (x : ℕ))) &&& (2 ^ n - 1))).testBit y = _
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    simp
  rw [mem_filter, St, St, mem_filter, mem_filter, t, Bool.and_eq_true, adj]
  exact ⟨fun h => ⟨⟨mem_univ y, h.2.1⟩, h.2.2⟩, fun h => ⟨mem_univ y, h.1.2, h.2⟩⟩

theorem scan_spec {m c : ℕ} (reg : ∀ x : Fin n, x ∈ St n m → cnt (Nat.land m (row n R x)) n = c) :
    ∀ k ≤ n, (scan n R m k c = c) ∧ (scan n R m k 99 = c ∨ ∀ i < k, m.testBit i = false) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, .inr fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2⟩ := ih (by omega)
    by_cases b : m.testBit k = true
    · have r := reg ⟨k, by omega⟩ (by simp [St, b])
      simp only at r
      have z : Nat.beq (Nat.land (Nat.shiftRight m k) 1) 0 = false := by rw [bit_eq, if_pos b]; rfl
      have e : scan n R m (k + 1) 99 = c := by
        rw [scan, z, cond_false, show Nat.beq 99 99 = true from rfl, cond_true, r]; exact i1
      refine ⟨?_, .inl e⟩
      by_cases q : c = 99
      · subst q; exact e
      · have q' : Nat.beq c 99 = false := by
          rw [← Bool.not_eq_true]; exact fun h => q (Nat.eq_of_beq_eq_true h)
        rw [scan, z, cond_false, q', cond_false, r, Nat.beq_refl, cond_true]; exact i1
    · have z : Nat.beq (Nat.land (Nat.shiftRight m k) 1) 0 = true := by rw [bit_eq, if_neg b]; rfl
      refine ⟨by rw [scan, z, cond_true]; exact i1, ?_⟩
      rw [scan, z, cond_true]
      refine i2.imp id fun h i hi => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact h i h'
      · simpa using b

/-- A nonempty regular set of the graph is not one that `allow` counts. -/
theorem no_bad (G : SimpleGraph (Fin n)) (adj : ∀ x y : Fin n, G.Adj x y ↔ R.testBit (n * x + y) = true) (hn : n < 99) {b : ℕ} (hb : 2 ^ n ≤ 1024 * b)
    (all : okBlocks allow n R b = true) {S : Finset (Fin n)} (ne : S.Nonempty) {d : ℕ} [∀ v, DecidablePred (G.Adj v)]
    (reg : ∀ v ∈ S, (S.filter (G.Adj v)).card = d) : allow S.card d = false := by
  obtain ⟨m, lt, rfl⟩ : ∃ m < 2 ^ n, St n m = S := by
    refine ⟨Nat.ofBits fun i : Fin n => decide (i ∈ S), Nat.ofBits_lt_two_pow _, ?_⟩
    ext i
    simp [St, Nat.testBit_ofBits_lt]
  have o := okBlocks_spec all m (by omega)
  obtain ⟨v, hv⟩ := ne
  have e : scan n R m n 99 = d := by
    refine (scan_spec (c := d) (fun x hx => (deg_eq G adj m x).trans (reg x hx)) n le_rfl).2.resolve_right fun h => ?_
    have := (mem_filter.1 hv).2
    rw [h v v.2] at this
    exact absurd this (by simp)
  have small : d < 99 := by
    have h1 := card_le_univ ((St n m).filter (G.Adj v))
    rw [reg v hv, Fintype.card_fin] at h1; omega
  rw [ok, e, Bool.or_eq_true, cnt_card] at o
  rcases o with o | o
  · have := Nat.le_of_ble_eq_true o; omega
  · simpa using o

/-- A clique of `r + 1` vertices is a regular set of degree `r`. -/
theorem of_clique {V : Type*} {G : SimpleGraph V} [∀ v, DecidablePred (G.Adj v)] {r : ℕ} (h : ¬ G.CliqueFree (r + 1)) :
    ∃ S : Finset V, S.card = r + 1 ∧ ∀ v ∈ S, (S.filter (G.Adj v)).card = r := by
  classical
  rw [SimpleGraph.CliqueFree] at h; push_neg at h
  obtain ⟨S, c, k⟩ := h
  refine ⟨S, k, fun v hv => ?_⟩
  rw [show S.filter (G.Adj v) = S.erase v from ?_, card_erase_of_mem hv, k]; · rfl
  ext x; rw [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.2.ne', h.1⟩, fun h => ⟨h.2, c hv h.2 h.1.symm⟩⟩

/-- An independent set is a regular set of degree 0. -/
theorem of_indep {V : Type*} {G : SimpleGraph V} [∀ v, DecidablePred (G.Adj v)] {s : ℕ} (h : ¬ G.IndepSetFree s) :
    ∃ S : Finset V, S.card = s ∧ ∀ v ∈ S, (S.filter (G.Adj v)).card = 0 := by
  classical
  rw [SimpleGraph.IndepSetFree] at h; push_neg at h
  obtain ⟨S, c, k⟩ := h
  refine ⟨S, k, fun v hv => card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx a => ?_)⟩
  exact c hv hx a.ne a

end N113.SmallLower
