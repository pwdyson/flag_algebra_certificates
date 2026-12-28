import N46.Coverage
import N113.CapEval

/-!
# What `phi` computes

`Phi G U M` is defined by degrees and sums over sets, so it is the same for isomorphic graphs; `phi_eq` says that the checker's `phi` is `Phi`
of the graph on `Fin 8` whose pairs are the bits of `a`.
-/

namespace N113

open Finset
open N46 (HoldsN nbit tri land_shift_one nbit_le byteAt force_eq tri_tab digit_eq digits_lt)

variable {V : Type*}

open scoped Classical in
noncomputable def C (G : SimpleGraph V) (U M : Finset V) (v : V) : ℕ :=
  (U.filter (G.Adj v)).card + (8 * (M.filter (G.Adj v)).card + 64 * if v ∈ M then 1 else 0)

open scoped Classical in
noncomputable def Phi (G : SimpleGraph V) (U M : Finset V) : ℕ :=
  ∑ v ∈ U, (128 * (∑ u ∈ U.filter (G.Adj v), C G U M u * C G U M u) + C G U M v) ^ 3

theorem C_image {X : Type*} [DecidableEq V] (G : SimpleGraph V) {e : X → V} (he : Function.Injective e) (U M : Finset X) (v : X) :
    C G (U.image e) (M.image e) (e v) = C (G.comap e) U M v := by
  classical
  unfold C
  have f : ∀ T : Finset X, ((T.image e).filter (G.Adj (e v))).card = (T.filter ((G.comap e).Adj v)).card := fun T => by
    rw [filter_image, card_image_of_injective _ he]; rfl
  have m : e v ∈ M.image e ↔ v ∈ M := by simp [he.eq_iff]
  rw [f U, f M]
  by_cases q : v ∈ M
  · rw [if_pos q, if_pos (m.2 q)]; congr
  · rw [if_neg q, if_neg fun h => q (m.1 h)]; congr

theorem Phi_image {X : Type*} [DecidableEq V] (G : SimpleGraph V) {e : X → V} (he : Function.Injective e) (U M : Finset X) :
    Phi G (U.image e) (M.image e) = Phi (G.comap e) U M := by
  classical
  unfold Phi
  rw [sum_image he.injOn]
  refine sum_congr rfl fun v _ => ?_
  rw [C_image G he, filter_image, sum_image he.injOn]
  congr 2
  congr 1
  refine sum_congr rfl fun u _ => by rw [C_image G he]

/-! ## The tables and the packed sums -/

theorem bit_eq (a i : ℕ) : bit a i = nbit a i := land_shift_one a i

theorem pop_eq : ∀ m < 256, pop m = ∑ i ∈ range 8, nbit m i := by decide +kernel

theorem rev_eq : ∀ r < 256, Nat.land (Nat.shiftRight revTab (Nat.mul 160 r)) 1461501637330902918203684832716283019655932542975 =
    ∑ i ∈ range 8, nbit r (7 - i) * (2 ^ 20) ^ i := by decide +kernel

theorem row_sum (a v n : ℕ) : row a v n = ∑ u ∈ range n, (if v = u then 0 else nbit a (byteAt N46.triTab (8 * v + u))) * 2 ^ u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih, row, add_comm (row a v n)]
    refine congrArg (· + row a v n) ?_
    refine (Nat.shiftLeft_eq _ _).trans ?_
    by_cases e : v = n
    · subst e; simp
    · have b : Nat.beq v n = false := Bool.eq_false_iff.2 fun h => e (Nat.eq_of_beq_eq_true h)
      rw [b, if_neg e, cond_false, bit_eq]; rfl

theorem small2 (a v u : ℕ) : (if v = u then 0 else nbit a (byteAt N46.triTab (8 * v + u))) < 2 := by
  split_ifs
  · norm_num
  · exact Nat.lt_succ_of_le (nbit_le _ _)

theorem row_lt (a v : ℕ) : row a v 8 < 2 ^ 8 := by rw [row_sum]; exact digits_lt _ (small2 a v) 8

theorem nbit_row (a : ℕ) (v u : Fin 8) : nbit (row a v 8) u = if v = u then 0 else nbit a (tri v u) := by
  rw [N46.nbit_eq, row_sum, digit_eq _ (small2 a v) u.2]
  by_cases e : v = u
  · subst e; simp
  · rw [if_neg e, if_neg (fun h => e (Fin.ext h)), tri_tab v u e]

theorem adj_sum (a n : ℕ) : adj a n = ∑ v ∈ range n, row a v 8 * (2 ^ 8) ^ v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih, adj, add_comm (adj a n), ← pow_mul]
    exact congrArg (· + adj a n) (Nat.shiftLeft_eq _ _)

theorem byteAt_adj (a : ℕ) {v : ℕ} (h : v < 8) : byteAt (adj a 8) v = row a v 8 := by
  have e : byteAt (adj a 8) v = adj a 8 / (2 ^ 8) ^ v % 2 ^ 8 := by
    unfold byteAt
    change (adj a 8 >>> (8 * v)) &&& (2 ^ 8 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [e, adj_sum]
  exact digit_eq _ (row_lt a) h

theorem dig_eq (P v : ℕ) : dig P v = P / (2 ^ 20) ^ v % 2 ^ 20 := by
  unfold dig
  change (P >>> (20 * v)) &&& (2 ^ 20 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

/-- One multiplication adds the digits at the ones of a byte. -/
theorem sumAt_eq {q : ℕ → ℕ} (hq : ∀ u, q u ≤ 2 ^ 16) {r : ℕ} (hr : r < 256) :
    sumAt (∑ u ∈ range 8, q u * (2 ^ 20) ^ u) r = ∑ u ∈ range 8, nbit r u * q u := by
  have e : sumAt (∑ u ∈ range 8, q u * (2 ^ 20) ^ u) r =
      ((∑ i ∈ range 8, nbit r (7 - i) * (2 ^ 20) ^ i) * ∑ u ∈ range 8, q u * (2 ^ 20) ^ u) / (2 ^ 20) ^ 7 % 2 ^ 20 := by
    rw [← rev_eq r hr, ← pow_mul]
    unfold sumAt
    change (_ >>> (20 * 7)) &&& (2 ^ 20 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    rfl
  let c : ℕ → ℕ := fun k => ∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k then nbit r (7 - i) * q j else 0
  have prod : (∑ i ∈ range 8, nbit r (7 - i) * (2 ^ 20) ^ i) * ∑ u ∈ range 8, q u * (2 ^ 20) ^ u = ∑ k ∈ range 15, c k * (2 ^ 20) ^ k := by
    rw [sum_mul_sum]
    simp only [c, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_range]
    rw [if_pos (by omega), pow_add]
    ring
  have small : ∀ k, c k < 2 ^ 20 := fun k => by
    have one : ∀ i ∈ range 8, (∑ j ∈ range 8, if i + j = k then nbit r (7 - i) * q j else 0) ≤ 2 ^ 16 := fun i _ => by
      rw [← sum_filter]
      have sub : (range 8).filter (fun j => i + j = k) ⊆ {k - i} := fun j hj => by
        have := (mem_filter.1 hj).2
        exact mem_singleton.2 (by omega)
      refine (sum_le_sum_of_subset sub).trans ?_
      rw [sum_singleton]
      calc _ ≤ 1 * 2 ^ 16 := Nat.mul_le_mul (nbit_le _ _) (hq _)
        _ = _ := one_mul _
    calc c k ≤ ∑ _i ∈ range 8, 2 ^ 16 := sum_le_sum one
      _ < 2 ^ 20 := by simp
  rw [e, prod, digit_eq c small (by norm_num)]
  simp (decide := true) only [c, sum_range_succ, sum_range_zero, if_true, if_false]
  ring

/-! ## Masks and sets -/

def setOf (U : ℕ) : Finset (Fin 8) := univ.filter fun v => nbit U v = 1

theorem mem_setOf {U : ℕ} {v : Fin 8} : v ∈ setOf U ↔ nbit U v = 1 := by simp [setOf]

theorem nbit_land (a b i : ℕ) : nbit (Nat.land a b) i = nbit a i * nbit b i := by
  unfold nbit
  rw [show Nat.land a b = a &&& b from rfl, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

variable {H : SimpleGraph (Fin 8)} {a : ℕ}

theorem row_adj (h : HoldsN H id a) (v u : Fin 8) : nbit (row a v 8) u = 1 ↔ H.Adj v u := by
  rw [nbit_row]
  by_cases e : v = u
  · subst e; simp
  · rw [if_neg e]; exact h v u e

theorem pop_land (h : HoldsN H id a) (v : Fin 8) (U : ℕ) [DecidablePred (H.Adj v)] :
    pop (Nat.land (row a v 8) U) = ((setOf U).filter (H.Adj v)).card := by
  have lt : Nat.land (row a v 8) U < 256 := lt_of_le_of_lt Nat.and_le_left (row_lt a v)
  rw [pop_eq _ lt, Finset.sum_range, card_filter, setOf, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [nbit_land]
  have r := row_adj h v u
  have l1 := nbit_le (row a v 8) u
  have l2 := nbit_le U u
  by_cases x : H.Adj v u
  · rw [r.2 x, if_pos x]; split_ifs <;> omega
  · have : nbit (row a v 8) u ≠ 1 := fun y => x (r.1 y)
    rw [show nbit (row a v 8) u = 0 by omega, if_neg x]; simp

theorem cVal_eq (h : HoldsN H id a) (v : Fin 8) (U M : ℕ) : cVal (row a v 8) U M v = C H (setOf U) (setOf M) v := by
  classical
  unfold cVal C
  rw [pop_land h, pop_land h, bit_eq]
  by_cases q : v ∈ setOf M
  · rw [if_pos q, mem_setOf.1 q]; rfl
  · have l := nbit_le M v
    have : nbit M v ≠ 1 := fun h => q (mem_setOf.2 h)
    rw [if_neg q, show nbit M v = 0 by omega]; rfl

/-- `c v` for `v` in `U`, 0 for the other vertices. -/
def cv (a U M v : ℕ) : ℕ := if nbit U v = 0 then 0 else cVal (row a v 8) U M v

theorem pop_le (m : ℕ) : pop m ≤ 15 := by
  unfold pop
  change _ &&& (2 ^ 4 - 1) ≤ _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := Nat.mod_lt (popTab.shiftRight (Nat.mul 4 m)) (by norm_num : 0 < 2 ^ 4)
  omega

theorem cv_le (a U M v : ℕ) : cv a U M v ≤ 256 := by
  unfold cv
  split_ifs
  · norm_num
  · have h1 := pop_le (Nat.land (row a v 8) U)
    have h2 := pop_le (Nat.land (row a v 8) M)
    have h3 := nbit_le M v
    change pop _ + (8 * pop _ + 64 * bit M v) ≤ _
    rw [bit_eq]; omega

theorem beq_zero {α : Type} (n : ℕ) (x y : α) : (bif Nat.beq n 0 then x else y) = if n = 0 then x else y := by
  cases n <;> rfl

theorem cAll_sum (a U M : ℕ) {n : ℕ} (hn : n ≤ 8) : cAll (adj a 8) U M n = ∑ v ∈ range n, cv a U M v * (2 ^ 20) ^ v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih (by omega), cAll, add_comm (cAll _ U M n), beq_zero, bit_eq, byteAt_adj a (by omega), ← pow_mul]
    exact congrArg (· + cAll (adj a 8) U M n) (Nat.shiftLeft_eq _ _)

theorem sqAll_sum (a U M : ℕ) {n : ℕ} (hn : n ≤ 8) :
    sqAll (cAll (adj a 8) U M 8) n = ∑ v ∈ range n, cv a U M v * cv a U M v * (2 ^ 20) ^ v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have d : dig (cAll (adj a 8) U M 8) n = cv a U M n := by
      rw [dig_eq, cAll_sum a U M le_rfl]
      exact digit_eq _ (fun v => lt_of_le_of_lt (cv_le a U M v) (by norm_num)) (by omega)
    rw [sum_range_succ, ← ih (by omega), sqAll, force_eq, d, add_comm (sqAll _ n), ← pow_mul]
    exact congrArg (· + sqAll (cAll (adj a 8) U M 8) n) (Nat.shiftLeft_eq _ _)

theorem phiSum_sum (a U M : ℕ) {n : ℕ} (hn : n ≤ 8) :
    phiSum (adj a 8) U (cAll (adj a 8) U M 8) (sqAll (cAll (adj a 8) U M 8) 8) n =
      ∑ v ∈ range n, if nbit U v = 0 then 0 else (128 * (∑ u ∈ range 8, nbit (row a v 8) u * (cv a U M u * cv a U M u)) + cv a U M v) ^ 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have d : dig (cAll (adj a 8) U M 8) n = cv a U M n := by
      rw [dig_eq, cAll_sum a U M le_rfl]
      exact digit_eq _ (fun v => lt_of_le_of_lt (cv_le a U M v) (by norm_num)) (by omega)
    have sq : ∀ u, cv a U M u * cv a U M u ≤ 2 ^ 16 := fun u =>
      (Nat.mul_le_mul (cv_le a U M u) (cv_le a U M u)).trans (by norm_num)
    have s : sumAt (sqAll (cAll (adj a 8) U M 8) 8) (byteAt (adj a 8) n) = ∑ u ∈ range 8, nbit (row a n 8) u * (cv a U M u * cv a U M u) := by
      rw [sqAll_sum a U M le_rfl, byteAt_adj a (by omega)]
      exact sumAt_eq sq (row_lt a n)
    rw [sum_range_succ, ← ih (by omega), phiSum, force_eq, d, s, add_comm (phiSum _ U _ _ n), beq_zero, bit_eq]
    refine congrArg (· + phiSum (adj a 8) U (cAll (adj a 8) U M 8) (sqAll (cAll (adj a 8) U M 8) 8) n) ?_
    split_ifs
    · rfl
    · rw [pow_succ, pow_two]
      exact (mul_assoc _ _ _).symm

theorem cv_eq (h : HoldsN H id a) (U M : ℕ) (v : Fin 8) : cv a U M v = if v ∈ setOf U then C H (setOf U) (setOf M) v else 0 := by
  unfold cv
  rw [cVal_eq h]
  have l := nbit_le U v
  simp only [mem_setOf]
  split_ifs <;> first | rfl | omega

/-- The checker's number is the invariant. -/
theorem phi_eq (h : HoldsN H id a) (U M : ℕ) : phi (adj a 8) U M = Phi H (setOf U) (setOf M) := by
  classical
  unfold phi
  have key : ∀ g : Fin 8 → ℕ, ∑ v ∈ setOf U, g v = ∑ v : Fin 8, if nbit U v = 1 then g v else 0 := fun g => by rw [setOf, sum_filter]
  rw [force_eq, force_eq, phiSum_sum a U M le_rfl, Finset.sum_range, Phi, key]
  refine sum_congr rfl fun v _ => ?_
  have l := nbit_le U v
  by_cases q : nbit U v = 1
  · have m : v ∈ setOf U := mem_setOf.2 q
    rw [if_pos q, if_neg (by omega), cv_eq h, if_pos m, Finset.sum_range]
    congr 2
    congr 1
    rw [sum_filter, ← sum_subset (subset_univ (setOf U))]
    · refine sum_congr rfl fun u hu => ?_
      rw [cv_eq h, if_pos hu]
      have r := row_adj h v u
      have l1 := nbit_le (row a v 8) u
      by_cases x : H.Adj v u
      · rw [r.2 x, if_pos x, one_mul]
      · have : nbit (row a v 8) u ≠ 1 := fun y => x (r.1 y)
        rw [show nbit (row a v 8) u = 0 by omega, if_neg x, zero_mul]
    · intro u _ hu
      rw [cv_eq h, if_neg hu]; rfl
  · rw [if_neg q, if_pos (by omega)]

end N113
