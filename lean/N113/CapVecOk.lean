import N113.Packed
import N113.CapEval

/-! Kernel checks: every packed vector of the cap's certificate has 32 digits of size at most `2^20` and is a palindrome. -/

namespace N113.Cap

open N46 (Tree force force_eq)

set_option maxRecDepth 100000

def treeAll (p : Nat → Bool) : Tree → Bool
  | .leaf v => p v
  | .node a b => treeAll p a && treeAll p b

theorem treeAll_get {p : Nat → Bool} {t : Tree} (h : treeAll p t = true) (i : Nat) : p (t.get i) = true := by
  induction t generalizing i with
  | leaf v => exact h
  | node a b iha ihb =>
    rw [treeAll, Bool.and_eq_true] at h
    rw [Tree.get]
    cases Nat.beq (Nat.land i 1) 0
    · exact ihb h.2 _
    · exact iha h.1 _

def okTable (t : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (vecAt t n) (fun x => okVec 64 32 1048576 x) && okTable t n

theorem okTable_spec {t n : Nat} (h : okTable t n = true) : ∀ l < n, okVec 64 32 1048576 (vecAt t l) = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [okTable, force_eq, Bool.and_eq_true] at h
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · exact ih h.2 l hl
    · exact h.1

theorem ok6 : treeAll (okVec 64 32 1048576) vec6 = true := by decide +kernel
theorem ok_0 : okTable t0 256 = true := by decide +kernel
theorem ok_1 : okTable t1 256 = true := by decide +kernel
theorem ok_2 : okTable t2 256 = true := by decide +kernel
theorem ok_3 : okTable t3 256 = true := by decide +kernel
theorem ok_4 : okTable t4 256 = true := by decide +kernel
theorem ok_5 : okTable t5 256 = true := by decide +kernel
theorem ok_6 : okTable t6 256 = true := by decide +kernel
theorem ok_7 : okTable t7 256 = true := by decide +kernel
theorem ok_8 : okTable t8 256 = true := by decide +kernel
theorem ok_9 : okTable t9 256 = true := by decide +kernel
theorem ok_10 : okTable t10 256 = true := by decide +kernel

theorem ok4 : vec4.All fun t => okTable t 256 = true := by
  simp only [vec4, Tree.All, ok_0, ok_1, ok_2, ok_3, ok_4, ok_5, ok_6, ok_7, ok_8, ok_9, ok_10, and_self]

/-- The packed vector of a flag with four roots, by its code. -/
def vec4N (c : ℕ) : ℕ := vecAt (vec4.get (Nat.land c 63)) (label c)

theorem label_lt (c : ℕ) : label c < 256 := by
  unfold label
  change _ &&& (2 ^ 8 - 1) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by norm_num)

theorem ok_vec4N (c : ℕ) : okVec 64 32 1048576 (vec4N c) = true := okTable_spec (ok4.get _) _ (label_lt c)
theorem ok_vec6 (i : ℕ) : okVec 64 32 1048576 (vec6.get i) = true := treeAll_get ok6 i

end N113.Cap
