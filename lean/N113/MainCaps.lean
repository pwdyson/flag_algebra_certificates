import N113.MainEval
import N113.CapScore
import N113.MainLogic

/-!
# The cap part of the main checker is the cap score

`capAll_eq`: read modulo `2^72`, the number computed by `capAll` is the cap score of the window; `capScore_le` bounds that score.
-/

namespace N113

open Finset
open N46 (HoldsN nbit nbit_le byteAt force_eq)

/-! ## Masks -/

theorem pop_card {m : ℕ} (h : m < 256) : pop m = (setOf m).card := by
  rw [pop_eq _ h, Finset.sum_range, setOf, card_filter]
  refine sum_congr rfl fun u _ => ?_
  have := nbit_le m u
  split_ifs <;> omega

theorem setOf_land (a b : ℕ) : setOf (Nat.land a b) = setOf a ∩ setOf b := by
  ext v
  rw [mem_inter, mem_setOf, mem_setOf, mem_setOf, nbit_land]
  exact mul_eq_one

theorem nbit_lor (a b i : ℕ) : nbit (Nat.lor a b) i = 1 ↔ nbit a i = 1 ∨ nbit b i = 1 := by
  unfold nbit
  rw [show Nat.lor a b = a ||| b from rfl, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem not255 : ∀ m < 256, ∀ v : Fin 8, nbit (Nat.sub 255 m) v = 1 ↔ nbit m v ≠ 1 := by decide +kernel

theorem but_lt : ∀ v : Fin 8, Nat.sub 255 (Nat.shiftLeft 1 v) < 256 := by decide +kernel

namespace Main

def tripF : List (Fin 8 × Fin 8 × Fin 8) := [
  (0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (0, 1, 4), (0, 2, 4), (1, 2, 4), (0, 3, 4), (1, 3, 4), (2, 3, 4),
  (0, 1, 5), (0, 2, 5), (1, 2, 5), (0, 3, 5), (1, 3, 5), (2, 3, 5), (0, 4, 5), (1, 4, 5), (2, 4, 5), (3, 4, 5),
  (0, 1, 6), (0, 2, 6), (1, 2, 6), (0, 3, 6), (1, 3, 6), (2, 3, 6), (0, 4, 6), (1, 4, 6), (2, 4, 6), (3, 4, 6),
  (0, 5, 6), (1, 5, 6), (2, 5, 6), (3, 5, 6), (4, 5, 6), (0, 1, 7), (0, 2, 7), (1, 2, 7), (0, 3, 7), (1, 3, 7),
  (2, 3, 7), (0, 4, 7), (1, 4, 7), (2, 4, 7), (3, 4, 7), (0, 5, 7), (1, 5, 7), (2, 5, 7), (3, 5, 7), (4, 5, 7),
  (0, 6, 7), (1, 6, 7), (2, 6, 7), (3, 6, 7), (4, 6, 7), (5, 6, 7)]

def Ts (p : Fin 8 × Fin 8 × Fin 8) : Finset (Fin 8) := {p.1, p.2.1, p.2.2}

/-- The mask of the set. -/
def sm (p : Fin 8 × Fin 8 × Fin 8) : ℕ := Nat.add (Nat.shiftLeft 1 p.1) (Nat.add (Nat.shiftLeft 1 p.2.1) (Nat.shiftLeft 1 p.2.2))

theorem trip_eq : triples = tripF.map fun p => (p.1.val, p.2.1.val, p.2.2.val) := by decide +kernel
theorem trip_nodup : (tripF.map Ts).Nodup := by decide +kernel
theorem trip_all : (univ : Finset (Fin 8)).powersetCard 3 = (tripF.map Ts).toFinset := by decide +kernel
theorem trip_mask : ∀ p ∈ tripF, setOf (sm p) = Ts p ∧ sm p < 256 := by decide +kernel
theorem trip_ne : ∀ p ∈ tripF, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by decide +kernel

variable {H : SimpleGraph (Fin 8)} {a : ℕ}

/-- The mask of the common non-neighbours. -/
def pm (a : ℕ) (p : Fin 8 × Fin 8 × Fin 8) : ℕ :=
  Nat.sub 255 (Nat.lor (sm p) (Nat.lor (row a p.1 8) (Nat.lor (row a p.2.1 8) (row a p.2.2 8))))

theorem pm_lt (a : ℕ) (p : Fin 8 × Fin 8 × Fin 8) : pm a p < 256 := lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)

theorem setOf_pm (h : HoldsN H id a) {p : Fin 8 × Fin 8 × Fin 8} (hp : p ∈ tripF) : setOf (pm a p) = nonNbr H (Ts p) := by
  obtain ⟨m, lt⟩ := trip_mask p hp
  have big : Nat.lor (sm p) (Nat.lor (row a p.1 8) (Nat.lor (row a p.2.1 8) (row a p.2.2 8))) < 2 ^ 8 :=
    Nat.or_lt_two_pow lt (Nat.or_lt_two_pow (row_lt a _) (Nat.or_lt_two_pow (row_lt a _) (row_lt a _)))
  ext v
  rw [mem_setOf, pm, not255 _ big, Ne, nbit_lor, nbit_lor, nbit_lor, row_adj h, row_adj h, row_adj h, ← mem_setOf, m, mem_nonNbr]
  simp only [Ts, mem_insert, mem_singleton, not_or, forall_eq_or_imp, forall_eq, H.adj_comm v]

/-! ## One vertex, one set -/

/-- The term of the vertex `v` in `capV`. -/
def tm (A S P v : ℕ) : ℕ := bif Nat.beq (bit S v) 0 then
      N46.force (Nat.sub 255 (Nat.shiftLeft 1 v)) fun R => Nat.mul (capW.get (phi A R S))
        (bif Nat.beq (bit P v) 0 then Nat.sub 16 (pop (Nat.land P R))
          else Nat.mul (Nat.sub (Nat.add (Nat.sub host 7) (pop (Nat.land P R))) 16) 4722366482869645213695)
      else 0

theorem capV_sum (A S P n : ℕ) : capV A S P n = ∑ v ∈ range n, tm A S P v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih, add_comm (capV A S P n)]; rfl

/-- The same term as an integer. -/
noncomputable def ct (H : SimpleGraph (Fin 8)) (S : Finset (Fin 8)) (v : Fin 8) : ℤ :=
  Wcap capW.get H (univ.erase v) S * (16 - (nonNbr H S ∩ univ.erase v).card - ((host : ℤ) - 7) * if v ∈ nonNbr H S then 1 else 0)

theorem cast_mul3 (g x c : ℕ) : ((Nat.mul g (Nat.mul x c) : ℕ) : ℤ) = g * ((x : ℤ) * (c : ℕ)) := by
  change ((g * (x * c) : ℕ) : ℤ) = _
  push_cast; rfl

theorem cast_subB {m k : ℕ} (h : 16 ≤ m) : ((Nat.sub (Nat.add m k) 16 : ℕ) : ℤ) = (m : ℤ) + k - 16 := by
  change ((m + k - 16 : ℕ) : ℤ) = _
  rw [Nat.cast_sub (by omega)]; push_cast; rfl

theorem neg_mod (g m k : ℤ) : g * ((m + k - 16) * ((4722366482869645213695 : ℕ) : ℤ)) ≡ g * (16 - k - m * 1) [ZMOD 2 ^ 72] := by
  refine Int.modEq_iff_dvd.2 ⟨-(g * (m + k - 16)), ?_⟩
  push_cast; ring

theorem tm_eq (h: HoldsN H id a) {p : Fin 8 × Fin 8 × Fin 8} (hp : p ∈ tripF) (tri : H.IsNClique 3 (Ts p)) (v : Fin 8) :
    (tm (adj a 8) (sm p) (pm a p) v : ℤ) ≡ (if v ∈ Ts p then 0 else ct H (Ts p) v) [ZMOD 2 ^ 72] := by
  obtain ⟨m, -⟩ := trip_mask p hp
  have inS : nbit (sm p) v = 1 ↔ v ∈ Ts p := by rw [← m, mem_setOf]
  have inP : nbit (pm a p) v = 1 ↔ v ∈ nonNbr H (Ts p) := by rw [← setOf_pm h hp, mem_setOf]
  have ls := nbit_le (sm p) v
  have lp := nbit_le (pm a p) v
  have lt : Nat.land (pm a p) (Nat.sub 255 (Nat.shiftLeft 1 v)) < 256 := lt_of_le_of_lt Nat.and_le_left (pm_lt a p)
  have c : pop (Nat.land (pm a p) (Nat.sub 255 (Nat.shiftLeft 1 v))) = (nonNbr H (Ts p) ∩ univ.erase v).card := by
    rw [pop_card lt, setOf_land, setOf_pm h hp, set_but]
  have c8 : (nonNbr H (Ts p) ∩ univ.erase v).card ≤ 8 := (card_le_univ _).trans (by simp)
  have ho : 16 ≤ host - 7 := by decide +kernel
  have hc : ((host - 7 : ℕ) : ℤ) = (host : ℤ) - 7 := by rw [Nat.cast_sub (by omega)]; rfl
  unfold tm ct
  rw [beq_zero, bit_eq, force_eq, beq_zero, bit_eq, c, phi_eq h, set_but, m]
  unfold Wcap
  rw [if_pos tri]
  generalize (nonNbr H (Ts p) ∩ univ.erase v).card = k at c8 ⊢
  generalize capW.get (Phi H (univ.erase v) (Ts p)) = g
  by_cases s : v ∈ Ts p
  · rw [if_pos s, if_neg (by rw [inS.2 s]; norm_num)]; exact Int.ModEq.refl _
  · have z : nbit (sm p) v = 0 := by have : nbit (sm p) v ≠ 1 := fun q => s (inS.1 q); omega
    rw [if_neg s, if_pos z]
    by_cases q : v ∈ nonNbr H (Ts p)
    · rw [if_pos q, if_neg (by rw [inP.2 q]; norm_num)]
      rw [cast_mul3, cast_subB (m := Nat.sub host 7) ho, show ((Nat.sub host 7 : ℕ) : ℤ) = (host : ℤ) - 7 from hc]
      exact neg_mod _ _ _
    · have z : nbit (pm a p) v = 0 := by have : nbit (pm a p) v ≠ 1 := fun r => q (inP.1 r); omega
      rw [if_neg q, if_pos z]
      have e : ((Nat.mul g (Nat.sub 16 k) : ℕ) : ℤ) = g * (16 - k) := by
        refine (Nat.cast_mul _ _).trans (congrArg _ ?_)
        change ((16 - k : ℕ) : ℤ) = _
        rw [Nat.cast_sub (by omega)]; rfl
      rw [e, mul_zero, sub_zero]

/-! ## All sets -/

theorem capS_eq (h : HoldsN H id a) {p : Fin 8 × Fin 8 × Fin 8} (hp : p ∈ tripF) :
    (capS (adj a 8) p.1 p.2.1 p.2.2 : ℤ) ≡ ∑ v, (if v ∈ Ts p then 0 else ct H (Ts p) v) [ZMOD 2 ^ 72] := by
  obtain ⟨n1, n2, n3⟩ := trip_ne p hp
  have r1 := row_adj h p.1 p.2.1
  have r2 := row_adj h p.1 p.2.2
  have r3 := row_adj h p.2.1 p.2.2
  have tri : H.IsNClique 3 (Ts p) ↔ H.Adj p.1 p.2.1 ∧ H.Adj p.1 p.2.2 ∧ H.Adj p.2.1 p.2.2 := SimpleGraph.is3Clique_triple_iff
  have test : Nat.mul (bit (byteAt (adj a 8) p.1) p.2.1) (Nat.mul (bit (byteAt (adj a 8) p.1) p.2.2) (bit (byteAt (adj a 8) p.2.1) p.2.2)) = 0 ↔
      ¬ H.IsNClique 3 (Ts p) := by
    rw [byteAt_adj a p.1.2, byteAt_adj a p.2.1.2, bit_eq, bit_eq, bit_eq, tri, ← r1, ← r2, ← r3]
    have l1 := nbit_le (row a p.1 8) p.2.1
    have l2 := nbit_le (row a p.1 8) p.2.2
    have l3 := nbit_le (row a p.2.1 8) p.2.2
    change nbit _ _ * (nbit _ _ * nbit _ _) = 0 ↔ _
    rw [Nat.mul_eq_zero, Nat.mul_eq_zero]
    omega
  unfold capS
  rw [beq_zero]
  by_cases q : H.IsNClique 3 (Ts p)
  · rw [if_neg fun z => test.1 z q, force_eq, force_eq, byteAt_adj a p.1.2, byteAt_adj a p.2.1.2, byteAt_adj a p.2.2.2]
    have e : capV (adj a 8) (sm p) (pm a p) 8 = ∑ v : Fin 8, tm (adj a 8) (sm p) (pm a p) v := by rw [capV_sum, Finset.sum_range]
    change ((capV (adj a 8) (sm p) (pm a p) 8 : ℕ) : ℤ) ≡ _ [ZMOD _]
    rw [e, Nat.cast_sum]
    exact N46.modEq_sum _ fun v _ => tm_eq h hp q v
  · rw [if_pos (test.2 q)]
    have z : ∀ v, (if v ∈ Ts p then (0 : ℤ) else ct H (Ts p) v) = 0 := fun v => by
      unfold ct Wcap; rw [if_neg q, zero_mul, ite_self]
    rw [sum_congr rfl fun v _ => z v, sum_const_zero]
    exact Int.ModEq.refl _

theorem capScore_swap (H : SimpleGraph (Fin 8)) :
    capScore 3 (Wcap capW.get H) (nonNbr H) 16 ((host : ℤ) - 7) univ = ∑ S ∈ (univ : Finset (Fin 8)).powersetCard 3, ∑ v, if v ∈ S then 0 else ct H S v := by
  unfold capScore
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have f : (univ.erase v).powersetCard 3 = ((univ : Finset (Fin 8)).powersetCard 3).filter fun S => v ∉ S := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_erase, subset_univ, true_and]
    exact and_comm
  rw [f, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases q : v ∈ S
  · rw [if_pos q, if_neg (not_not.2 q)]
  · rw [if_neg q, if_pos q]; rfl

theorem capAll_acc (A : ℕ) (l : List (ℕ × ℕ × ℕ)) (acc : ℕ) : capAll A l acc = acc + (l.map fun p => capS A p.1 p.2.1 p.2.2).sum := by
  induction l generalizing acc with
  | nil => rfl
  | cons p l ih => rw [capAll, force_eq, ih, List.map_cons, List.sum_cons, ← add_assoc]; rfl

theorem modEq_list {α : Type*} {n : ℤ} (l : List α) {f g : α → ℤ} (h : ∀ x ∈ l, f x ≡ g x [ZMOD n]) : (l.map f).sum ≡ (l.map g).sum [ZMOD n] := by
  induction l with
  | nil => exact Int.ModEq.refl _
  | cons x l ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))

theorem capAll_eq (h : HoldsN H id a) :
    ((capAll (adj a 8) triples 0 : ℕ) : ℤ) ≡ capScore 3 (Wcap capW.get H) (nonNbr H) 16 ((host : ℤ) - 7) univ [ZMOD 2 ^ 72] := by
  rw [capScore_swap, trip_all, List.sum_toFinset _ trip_nodup, List.map_map, capAll_acc, zero_add, trip_eq, List.map_map, Nat.cast_list_sum, List.map_map]
  exact modEq_list _ fun p hp => capS_eq h hp

/-! ## A bound -/

theorem capW_ok : Cap.treeAll (fun g => Nat.ble g gmax) capW = true := by decide +kernel

theorem capScore_le (H : SimpleGraph (Fin 8)) :
    |capScore 3 (Wcap capW.get H) (nonNbr H) 16 ((host : ℤ) - 7) univ| ≤ 8 * (35 * (gmax * (host + 25))) := by
  have t : ∀ v S, |Wcap capW.get H (univ.erase v) S * (16 - (nonNbr H S ∩ univ.erase v).card - ((host : ℤ) - 7) * if v ∈ nonNbr H S then 1 else 0)| ≤
      gmax * (host + 25) := fun v S => by
    have w : |Wcap capW.get H (univ.erase v) S| ≤ (gmax : ℤ) := by
      unfold Wcap
      split_ifs
      · rw [Nat.abs_cast]; exact_mod_cast Nat.le_of_ble_eq_true (Cap.treeAll_get capW_ok _)
      · simp
    have c8 : (nonNbr H S ∩ univ.erase v).card ≤ 8 := (card_le_univ _).trans (by simp)
    have c8' : ((nonNbr H S ∩ univ.erase v).card : ℤ) ≤ 8 := by exact_mod_cast c8
    have c0 : (0 : ℤ) ≤ (nonNbr H S ∩ univ.erase v).card := by positivity
    have ho : (7 : ℤ) ≤ host := by decide +kernel
    rw [abs_mul]
    refine mul_le_mul w ?_ (abs_nonneg _) (by positivity)
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  unfold capScore
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have one : ∀ v ∈ (univ : Finset (Fin 8)), |∑ S ∈ (univ.erase v).powersetCard 3, Wcap capW.get H (univ.erase v) S *
      (16 - (nonNbr H S ∩ univ.erase v).card - ((host : ℤ) - 7) * if v ∈ nonNbr H S then 1 else 0)| ≤ 35 * (gmax * (host + 25)) := fun v _ => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => t v S).trans (le_of_eq ?_))
    rw [card_powersetCard, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  refine (sum_le_card_nsmul _ _ _ one).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

end Main

end N113
