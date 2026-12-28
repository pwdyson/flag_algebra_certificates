import N113.NineInv

/-!
# Labels of codes: root bits choose the row, tail bits the entry

`label_inv`: from one kernel check of the 1,024 rows, the label of a code does not change under the five moves.
-/

namespace N113.Nine

open N46 (Tree force force_eq tri)

set_option maxRecDepth 100000

def rowMv : Fin 5 → Nat → Nat
  | 0 => rowMv0
  | 1 => rowMv1
  | 2 => rowMv2
  | 3 => rowMv3
  | 4 => rowMv4

def tail : Fin 5 → Nat → Nat
  | 0 => tail0
  | 1 => tail1
  | 2 => tail2
  | 3 => tail3
  | 4 => tail4

theorem rowMv_spec (k : Fin 5) (T : ℕ) {t : ℕ} (h : t < 2048) : dg (rowMv k T) t = dg T (tail k t) := by
  fin_cases k
  · exact rowMv0_spec T h
  · exact rowMv1_spec T h
  · exact rowMv2_spec T h
  · exact rowMv3_spec T h
  · exact rowMv4_spec T h

/-- The place where bit `j` of a moved code comes from. -/
def src (k : Fin 5) (j : ℕ) : ℕ := tri (gen k (hi j)) (gen k (lo j))

theorem src_side : ∀ k : Fin 5, ∀ j < 21, src k j < 21 ∧ (src k j < 10 ↔ j < 10) := by decide +kernel

theorem tail_mv : ∀ k : Fin 5, ∀ t < 2048, tail k t = mv k (1024 * t) / 1024 % 2048 := by decide +kernel

theorem div_bit (c j : ℕ) : (c / 1024).testBit j = c.testBit (10 + j) := by
  rw [show 1024 = 2 ^ 10 from rfl, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem mod_bit (c j : ℕ) : (c % 1024).testBit j = (decide (j < 10) && c.testBit j) := Nat.testBit_mod_two_pow c 10 j

theorem root_part (k : Fin 5) (c : ℕ) : mv k c % 2 ^ 21 % 1024 = mv k (c % 1024) % 1024 :=
  Nat.eq_of_testBit_eq fun j => by
    rw [mod_bit, mod_bit, Nat.testBit_mod_two_pow]
    by_cases hj : j < 10
    · have s := src_side k j (by omega)
      rw [mv_bit k c j (by omega), mv_bit k (c % 1024) j (by omega)]
      change _ = (_ && (c % 1024).testBit (src k j))
      rw [mod_bit, decide_eq_true (s.2.2 hj), decide_eq_true (show j < 21 by omega), Bool.true_and, Bool.true_and]; rfl
    · rw [decide_eq_false hj, Bool.false_and, Bool.false_and]

theorem tail_part (k : Fin 5) {c : ℕ} (hc : c < 2 ^ 21) : mv k c % 2 ^ 21 / 1024 = tail k (c / 1024) := by
  rw [tail_mv k _ (by omega)]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [div_bit, Nat.testBit_mod_two_pow, show 2048 = 2 ^ 11 from rfl, Nat.testBit_mod_two_pow, div_bit]
  by_cases hj : j < 11
  · have s := src_side k (10 + j) (by omega)
    have ge : ¬ src k (10 + j) < 10 := fun h => by have := s.2.1 h; omega
    rw [mv_bit k c _ (by omega), mv_bit k _ _ (by omega), decide_eq_true hj, decide_eq_true (show 10 + j < 21 by omega), Bool.true_and, Bool.true_and]
    change c.testBit (src k (10 + j)) = (1024 * (c / 1024)).testBit (src k (10 + j))
    generalize src k (10 + j) = i at ge
    rw [show 1024 = 2 ^ 10 from rfl, Nat.testBit_two_pow_mul, decide_eq_true (show i ≥ 10 by omega), Bool.true_and, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, show 10 + (i - 10) = i by omega]
  · rw [decide_eq_false hj, decide_eq_false (show ¬ 10 + j < 21 by omega), Bool.false_and, Bool.false_and]

/-- The label of a code in a tree of 1,024 rows. -/
def labelN (tr : Tree) (c : ℕ) : ℕ := dg (tr.get (c % 1024)) (c / 1024)

/-- Row `r` against the rows of its five moves. -/
def rowOk (tr : Tree) (r : Nat) : Bool :=
  force (tr.get r) fun T =>
    Nat.beq (rowMv0 (tr.get (Nat.land (mv0 r) 1023))) T && (Nat.beq (rowMv1 (tr.get (Nat.land (mv1 r) 1023))) T &&
    (Nat.beq (rowMv2 (tr.get (Nat.land (mv2 r) 1023))) T && (Nat.beq (rowMv3 (tr.get (Nat.land (mv3 r) 1023))) T &&
    Nat.beq (rowMv4 (tr.get (Nat.land (mv4 r) 1023))) T)))

def rowsOk (tr : Tree) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (Nat.add start n) (rowOk tr) && rowsOk tr start n

theorem rowOk_spec {tr : Tree} {r : ℕ} (h : rowOk tr r = true) (k : Fin 5) : rowMv k (tr.get (mv k r % 1024)) = tr.get r := by
  have e : ∀ x, Nat.land x 1023 = x % 1024 := fun x => Nat.and_two_pow_sub_one_eq_mod x 10
  simp only [rowOk, force_eq, Bool.and_eq_true, Nat.beq_eq, e] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem rowsOk_spec {tr : Tree} {s n : ℕ} (h : rowsOk tr s n = true) : ∀ r, s ≤ r → r < s + n → rowOk tr r = true := by
  induction n with
  | zero => intro r h1 h2; omega
  | succ n ih =>
    rw [rowsOk, force_eq, Bool.and_eq_true] at h
    intro r h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show r < Nat.succ (s + n) from h2) with hr | rfl
    · exact ih h.2 r h1 hr
    · exact h.1

theorem label_inv {tr : Tree} (h : ∀ r < 1024, rowOk tr r = true) : ∀ c < 2 ^ 21, ∀ k, labelN tr (mv k c % 2 ^ 21) = labelN tr c := by
  intro c hc k
  unfold labelN
  rw [root_part, tail_part k hc, ← rowMv_spec k _ (by omega), rowOk_spec (h _ (Nat.mod_lt _ (by norm_num))) k]

end N113.Nine
