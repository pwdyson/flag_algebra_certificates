import N46.Flag
import N46.Counting

/-!
# The checker is right: `check a = true` gives a negative window score

`a` holds the pairs of a window `e : Fin 8 ↪ V` of `G`, bit `tri x y` for the pair `{x, y}`.
-/

namespace N46

open Finset

/-- The root sets with their complements: four roots, then the four others. -/
def rows : List (List (Fin 8)) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 4, 3, 5, 6, 7], [0, 1, 2, 5, 3, 4, 6, 7], [0, 1, 2, 6, 3, 4, 5, 7], [0, 1, 2, 7, 3, 4, 5, 6], [0, 1, 3, 4, 2, 5, 6, 7], [0, 1, 3, 5, 2, 4, 6, 7], [0, 1, 3, 6, 2, 4, 5, 7], [0, 1, 3, 7, 2, 4, 5, 6], [0, 1, 4, 5, 2, 3, 6, 7], [0, 1, 4, 6, 2, 3, 5, 7], [0, 1, 4, 7, 2, 3, 5, 6], [0, 1, 5, 6, 2, 3, 4, 7], [0, 1, 5, 7, 2, 3, 4, 6], [0, 1, 6, 7, 2, 3, 4, 5], [0, 2, 3, 4, 1, 5, 6, 7], [0, 2, 3, 5, 1, 4, 6, 7], [0, 2, 3, 6, 1, 4, 5, 7], [0, 2, 3, 7, 1, 4, 5, 6], [0, 2, 4, 5, 1, 3, 6, 7], [0, 2, 4, 6, 1, 3, 5, 7], [0, 2, 4, 7, 1, 3, 5, 6], [0, 2, 5, 6, 1, 3, 4, 7], [0, 2, 5, 7, 1, 3, 4, 6], [0, 2, 6, 7, 1, 3, 4, 5], [0, 3, 4, 5, 1, 2, 6, 7], [0, 3, 4, 6, 1, 2, 5, 7], [0, 3, 4, 7, 1, 2, 5, 6], [0, 3, 5, 6, 1, 2, 4, 7], [0, 3, 5, 7, 1, 2, 4, 6], [0, 3, 6, 7, 1, 2, 4, 5], [0, 4, 5, 6, 1, 2, 3, 7], [0, 4, 5, 7, 1, 2, 3, 6], [0, 4, 6, 7, 1, 2, 3, 5], [0, 5, 6, 7, 1, 2, 3, 4], [1, 2, 3, 4, 0, 5, 6, 7], [1, 2, 3, 5, 0, 4, 6, 7], [1, 2, 3, 6, 0, 4, 5, 7], [1, 2, 3, 7, 0, 4, 5, 6], [1, 2, 4, 5, 0, 3, 6, 7], [1, 2, 4, 6, 0, 3, 5, 7], [1, 2, 4, 7, 0, 3, 5, 6], [1, 2, 5, 6, 0, 3, 4, 7], [1, 2, 5, 7, 0, 3, 4, 6], [1, 2, 6, 7, 0, 3, 4, 5], [1, 3, 4, 5, 0, 2, 6, 7], [1, 3, 4, 6, 0, 2, 5, 7], [1, 3, 4, 7, 0, 2, 5, 6], [1, 3, 5, 6, 0, 2, 4, 7], [1, 3, 5, 7, 0, 2, 4, 6], [1, 3, 6, 7, 0, 2, 4, 5], [1, 4, 5, 6, 0, 2, 3, 7], [1, 4, 5, 7, 0, 2, 3, 6], [1, 4, 6, 7, 0, 2, 3, 5], [1, 5, 6, 7, 0, 2, 3, 4], [2, 3, 4, 5, 0, 1, 6, 7], [2, 3, 4, 6, 0, 1, 5, 7], [2, 3, 4, 7, 0, 1, 5, 6], [2, 3, 5, 6, 0, 1, 4, 7], [2, 3, 5, 7, 0, 1, 4, 6], [2, 3, 6, 7, 0, 1, 4, 5], [2, 4, 5, 6, 0, 1, 3, 7], [2, 4, 5, 7, 0, 1, 3, 6], [2, 4, 6, 7, 0, 1, 3, 5], [2, 5, 6, 7, 0, 1, 3, 4], [3, 4, 5, 6, 0, 1, 2, 7], [3, 4, 5, 7, 0, 1, 2, 6], [3, 4, 6, 7, 0, 1, 2, 5], [3, 5, 6, 7, 0, 1, 2, 4], [4, 5, 6, 7, 0, 1, 2, 3]]

def ta (k : Fin 6) : ℕ := ([4, 4, 4, 5, 5, 6] : List ℕ).getD k 0
def tb (k : Fin 6) : ℕ := ([5, 6, 7, 6, 7, 7] : List ℕ).getD k 0

/-- Flag number `k` of a row: its four roots and two of the others. -/
def flag (r : List (Fin 8)) (k : Fin 6) (i : Fin 6) : Fin 8 :=
  r.getD (if i.val < 4 then i.val else if i.val = 4 then ta k else tb k) 0

def place (r : List (Fin 8)) (k : Fin 6) (j : ℕ) : ℕ := tri (flag r k (hi j)) (flag r k (lo j))

def recOf (r : List (Fin 8)) : Rec :=
  ⟨gather (place r 0), gather (place r 1), gather (place r 2), gather (place r 3), gather (place r 4), gather (place r 5)⟩

theorem sched_eq : sched = rows.map recOf := by
  have : ∀ x y : Rec, x.g0 = y.g0 ∧ x.g1 = y.g1 ∧ x.g2 = y.g2 ∧ x.g3 = y.g3 ∧ x.g4 = y.g4 ∧ x.g5 = y.g5 → x = y := by
    rintro ⟨⟩ ⟨⟩ h; simp_all
  refine List.ext_getElem (by decide +kernel) fun i h1 h2 => this _ _ ?_
  revert i
  have : ∀ i : Fin 70, (sched.getD i ⟨0,0,0,0,0,0⟩).g0 = (recOf (rows.getD i [])).g0 ∧
      (sched.getD i ⟨0,0,0,0,0,0⟩).g1 = (recOf (rows.getD i [])).g1 ∧ (sched.getD i ⟨0,0,0,0,0,0⟩).g2 = (recOf (rows.getD i [])).g2 ∧
      (sched.getD i ⟨0,0,0,0,0,0⟩).g3 = (recOf (rows.getD i [])).g3 ∧ (sched.getD i ⟨0,0,0,0,0,0⟩).g4 = (recOf (rows.getD i [])).g4 ∧
      (sched.getD i ⟨0,0,0,0,0,0⟩).g5 = (recOf (rows.getD i [])).g5 := by decide +kernel
  intro i h1 h2
  have l : sched.length = 70 := by decide +kernel
  have l' : rows.length = 70 := by decide +kernel
  have := this ⟨i, l ▸ h1⟩
  simpa only [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (l' ▸ l ▸ h1 : i < rows.length), List.getElem_map] using this

/-! ## The sets behind the rows -/

def Rset (r : List (Fin 8)) : Finset (Fin 8) := (univ.filter fun i : Fin 6 => i.val < 4).image (flag r 0)
def Pset (r : List (Fin 8)) (k : Fin 6) : Finset (Fin 8) := (univ.filter fun i : Fin 6 => ¬ i.val < 4).image (flag r k)

/-- The weight of a pair of tails. -/
def W (i j : Fin 6) : ℤ := if i = j then 1 else if i.val + j.val = 5 then 780 else 20

theorem rows_nodup : (rows.map Rset).Nodup := by decide +kernel
theorem rows_all : (univ : Finset (Fin 8)).powersetCard 4 = (rows.map Rset).toFinset := by decide +kernel
theorem flag_inj : ∀ r ∈ rows, ∀ k, ∀ i j, flag r k i = flag r k j → i = j := by decide +kernel
theorem flag_root : ∀ r ∈ rows, ∀ k, ∀ i : Fin 6, i.val < 4 → flag r k i = flag r 0 i := by decide +kernel
theorem tails_inj : ∀ r ∈ rows, ∀ i j, Pset r i = Pset r j → i = j := by decide +kernel
theorem tails_all : ∀ r ∈ rows, (univ \ Rset r).powersetCard 2 = univ.image (Pset r) := by decide +kernel
theorem inter_card : ∀ r ∈ rows, ∀ i j, (Pset r i ∩ Pset r j).card = if i = j then 2 else if i.val + j.val = 5 then 0 else 1 := by
  decide +kernel
theorem place_lt : ∀ r ∈ rows, ∀ k, ∀ j < 15, place r k j < 28 := by decide +kernel
theorem hi_lo_root : ∀ j < 6, (hi j).val < 4 ∧ (lo j).val < 4 := by decide +kernel

variable {V : Type*}

/-- `a` holds the pairs of the window `e` of `G`. -/
def Holds (G : SimpleGraph V) (e : Fin 8 → V) (a : ℕ) : Prop :=
  ∀ x y : Fin 8, x ≠ y → (nbit a (tri x y) = 1 ↔ G.Adj (e x) (e y))

theorem code_flag {G : SimpleGraph V} {e : Fin 8 → V} {a : ℕ} (h : Holds G e a) {r : List (Fin 8)} (hr : r ∈ rows)
    (k : Fin 6) : pick (spread a 28) (gather (place r k)) = code G (e ∘ flag r k) := by
  classical
  rw [pick_eq a _ (place_lt r hr k), code]
  refine sum_congr rfl fun j hj => ?_
  have ne : flag r k (hi j) ≠ flag r k (lo j) := fun q => hi_ne_lo j (mem_range.1 hj) (flag_inj r hr k _ _ q)
  have := h _ _ ne
  have le := nbit_le a (place r k j)
  congr 1
  unfold place at le ⊢
  by_cases q : G.Adj (e (flag r k (hi j))) (e (flag r k (lo j)))
  · rw [this.2 q]; exact (if_pos q).symm
  · have : nbit a (tri (flag r k (hi j)) (flag r k (lo j))) ≠ 1 := fun z => q (this.1 z)
    rw [show nbit a (tri (flag r k (hi j)) (flag r k (lo j))) = 0 by omega]; exact (if_neg q).symm

theorem code_root (G : SimpleGraph V) (e : Fin 6 → V) :
    Nat.land (code G e) 63 = code G e % 2 ^ 6 := Nat.and_two_pow_sub_one_eq_mod _ 6

theorem root_eq (G : SimpleGraph V) (e : Fin 8 → V) {r : List (Fin 8)} (hr : r ∈ rows) (k : Fin 6) :
    Nat.land (code G (e ∘ flag r k)) 63 = Nat.land (code G (e ∘ flag r 0)) 63 := by
  classical
  have cut : ∀ f : Fin 6 → V, code G f % 2 ^ 6 =
      (∑ j ∈ range 6, (if G.Adj (f (hi j)) (f (lo j)) then 1 else 0) * 2 ^ j) % 2 ^ 6 := fun f => by
    rw [code, ← sum_range_add_sum_Ico _ (by norm_num : 6 ≤ 15), Nat.add_mod,
      (Nat.dvd_iff_mod_eq_zero (m := 2 ^ 6)).1 (dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow 2 (mem_Ico.1 hj).1) _), add_zero, Nat.mod_mod]
  rw [code_root, code_root, cut, cut]
  refine congrArg (· % 2 ^ 6) (sum_congr rfl fun j hj => ?_)
  obtain ⟨h1, h2⟩ := hi_lo_root j (mem_range.1 hj)
  simp only [Function.comp, flag_root r hr k _ h1, flag_root r hr k _ h2]
  congr

/-- The packed vector of flag `k` of row `r`. -/
noncomputable def X (G : SimpleGraph V) (e : Fin 8 → V) (r : List (Fin 8)) (k : Fin 6) : ℕ := vecN (code G (e ∘ flag r k))

theorem quad_eq (x : Fin 6 → ℕ) :
    ((quad (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) : ℕ) : ℤ) = ∑ i, ∑ j, W i j * ((x i : ℤ) * x j) := by
  simp only [quad, force_eq, Nat.add_eq, Nat.mul_eq, Fin.sum_univ_six, W]
  push_cast
  simp (decide := true) only [if_true, if_false]
  ring

theorem rootSum_eq {G : SimpleGraph V} {e : Fin 8 → V} {a : ℕ} (h : Holds G e a) {r : List (Fin 8)} (hr : r ∈ rows) :
    ((rootSum (spread a 28) (recOf r) : ℕ) : ℤ) = ∑ i, ∑ j, W i j * ((X G e r i : ℤ) * X G e r j) := by
  rw [← quad_eq (X G e r)]
  simp only [rootSum, force_eq, recOf, code_flag h hr, X, vecN, root_eq G e hr]

theorem total_eq (s : ℕ) (l : List Rec) (acc : ℕ) : total s l acc = acc + (l.map (rootSum s)).sum := by
  induction l generalizing acc with
  | nil => rfl
  | cons r l ih => rw [total, force_eq, ih, List.map_cons, List.sum_cons, ← add_assoc]; rfl

/-! ## The score from the rows -/

theorem lists_flag {e : Fin 8 → V} (he : Function.Injective e) [DecidableEq V] {r : List (Fin 8)} (hr : r ∈ rows) (k : Fin 6) :
    Lists (e ∘ flag r k) ((Rset r).image e) ((Pset r k).image e) where
  inj := fun i j h => flag_inj r hr k i j (he h)
  root := fun x => by
    simp only [Rset, mem_image, mem_filter, mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by rw [flag_root r hr k i hi]⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, by rw [flag_root r hr k i hi]⟩
  tail := fun x => by
    simp only [Pset, mem_image, mem_filter, mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩

theorem score_image {ι : Type*} [Fintype ι] [DecidableEq V] (F : Finset V → Finset V → ι → ℤ) {e : Fin 8 → V}
    (he : Function.Injective e) :
    score F (univ.image e) = score (fun R P => F (R.image e) (P.image e)) univ := by
  have inj := image_injective he
  have ps : ∀ (s : Finset (Fin 8)) (n : ℕ), (s.image e).powersetCard n = (s.powersetCard n).image (image e) := fun s n => by
    ext t
    simp only [mem_powersetCard, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨u, hu, rfl⟩ := subset_image_iff.1 h1
      exact ⟨u, ⟨by exact_mod_cast hu, by rwa [card_image_of_injective _ he] at h2⟩, rfl⟩
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨image_subset_image h1, by rw [card_image_of_injective _ he, h2]⟩
  unfold score
  rw [ps, sum_image inj.injOn]
  refine sum_congr rfl fun R _ => ?_
  rw [← image_sdiff _ _ he, ps, sum_image inj.injOn]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_image inj.injOn]
  refine sum_congr rfl fun Q _ => ?_
  unfold wt dot
  rw [← image_inter _ _ he, card_image_of_injective _ he]

theorem score_rows {ι : Type*} [Fintype ι] (F : Finset (Fin 8) → Finset (Fin 8) → ι → ℤ) :
    score F univ = (rows.map fun r => ∑ i, ∑ j, W i j * dot F (Rset r) (Pset r i) (Pset r j)).sum := by
  unfold score
  rw [rows_all, List.sum_toFinset _ rows_nodup, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  simp only [Function.comp]
  have inj : Set.InjOn (Pset r) (univ : Finset (Fin 6)) := fun i _ j _ h => tails_inj r hr i j h
  rw [tails_all r hr, sum_image inj]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  unfold wt W
  rw [inter_card r hr i j]
  split_ifs <;> simp_all

theorem negative_spec {z : ℕ} (h : negative z = true) :
    ((2 : ℤ) ^ 61 - 2 + 2) * (2 ^ 64) ^ 47 < ((z : ℤ) + (2 ^ 64) ^ 47) % (2 ^ 64) ^ (47 + 1) := by
  have key : ∀ b m : ℕ, negAt b m z = true → 2 ^ 61 * 2 ^ m < (z + 2 ^ m) % 2 ^ b := fun b m h => by
    unfold negAt at h
    have h := Nat.le_of_ble_eq_true h
    rw [land_pred] at h
    have e1 : Nat.shiftLeft (Nat.pow 2 61) m = 2 ^ 61 * 2 ^ m := Nat.shiftLeft_eq _ _
    have e2 : Nat.shiftLeft 1 m = 2 ^ m := (Nat.shiftLeft_eq _ _).trans (one_mul _)
    rw [e1, e2] at h
    exact h
  have k := key 3072 3008 h
  rw [show 3008 = 64 * 47 from rfl, show 3072 = 64 * (47 + 1) from rfl, pow_mul, pow_mul] at k
  rw [sub_add_cancel]
  exact_mod_cast k

theorem modEq_sum {α : Type*} {n : ℤ} (t : Finset α) {f g : α → ℤ} (h : ∀ x ∈ t, f x ≡ g x [ZMOD n]) :
    ∑ x ∈ t, f x ≡ ∑ x ∈ t, g x [ZMOD n] := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Int.ModEq.refl _
  | insert x t hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (h x (mem_insert_self _ _)).add (ih fun y hy => h y (mem_insert_of_mem hy))

/-- The dot product of two flags' vectors is the middle coefficient. -/
theorem dot_eq (inv : Inv) [DecidableEq V] (G : SimpleGraph V) {e : Fin 8 → V} (he : Function.Injective e)
    {r : List (Fin 8)} (hr : r ∈ rows) (i j : Fin 6) :
    dot (fun R P => F G (R.image e) (P.image e)) (Rset r) (Pset r i) (Pset r j) =
      conv 48 (entry (X G e r i)) (entry (X G e r j)) 47 := by
  have m := conv_middle (entry (X G e r i)) (entry (X G e r j)) (entry_spec (okVec_vecN (code G (e ∘ flag r j)))).2.1
  refine Eq.trans ?_ m.symm
  rw [dot, sum_range]
  refine sum_congr rfl fun t _ => ?_
  rw [F_eq inv G (lists_flag he hr i), F_eq inv G (lists_flag he hr j)]
  rfl

/-- Main link: an accepted window has a negative score. -/
theorem score_neg (inv : Inv) [DecidableEq V] (G : SimpleGraph V) {e : Fin 8 → V} (he : Function.Injective e) {a : ℕ}
    (h : Holds G e a) (hc : check a = true) : score (F G) (univ.image e) < 0 := by
  have neg : negative (total (spread a 28) sched 0) = true := by rwa [check, force_eq] at hc
  let A : List (Fin 8) → Fin 6 → ℕ → ℤ := fun r k => entry (X G e r k)
  have sp := fun r k => entry_spec (okVec_vecN (code G (e ∘ flag r k)))
  let s : ℕ → ℤ := fun k => (rows.map fun r => ∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k).sum
  have bound : ∀ k, |s k| ≤ 2 ^ 61 - 2 := fun k => by
    have one : ∀ r, |∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k| ≤ 5166 * (48 * (2 ^ 18 * 2 ^ 18)) := fun r => by
      calc _ ≤ ∑ i, ∑ j, W i j * (48 * (2 ^ 18 * 2 ^ 18)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
            have w : 0 ≤ W i j := by unfold W; split_ifs <;> norm_num
            rw [abs_mul, abs_of_nonneg w]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast abs_conv_le (sp r i).1 (sp r j).1 k) w
        _ = _ := by simp only [← sum_mul]; congr 1
    have gen : ∀ l : List (List (Fin 8)), |(l.map fun r => ∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k).sum| ≤
        l.length * (5166 * (48 * (2 ^ 18 * 2 ^ 18))) := fun l => by
      induction l with
      | nil => simp
      | cons r l ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        have := abs_add_le (∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k)
          (l.map fun r => ∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k).sum
        have := one r
        push_cast
        linarith
    refine (gen rows).trans ?_
    rw [show rows.length = 70 by decide +kernel]
    norm_num
  have cong : ((total (spread a 28) sched 0 : ℕ) : ℤ) ≡ pack (2 ^ 64) 96 s [ZMOD (2 ^ 64) ^ (47 + 1)] := by
    have one : ∀ r ∈ rows, ((rootSum (spread a 28) (recOf r) : ℕ) : ℤ) ≡
        pack (2 ^ 64) 96 (fun k => ∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k) [ZMOD (2 ^ 64) ^ (47 + 1)] := fun r hr => by
      rw [rootSum_eq h hr]
      have : pack (2 ^ 64) 96 (fun k => ∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k) =
          ∑ i, ∑ j, W i j * (pack (2 ^ 64) 48 (A r i) * pack (2 ^ 64) 48 (A r j)) := by
        simp only [pack_mul, pack_sum]
        have := pack_sum (univ : Finset (Fin 6)) (2 ^ 64) 96 (fun _ => 1) fun i k => ∑ j, W i j * conv 48 (A r i) (A r j) k
        simp only [one_mul] at this
        exact this.symm
      rw [this]
      exact modEq_sum _ fun i _ => modEq_sum _ fun j _ => ((sp r i).2.2.mul (sp r j).2.2).mul_left _
    rw [total_eq, zero_add, sched_eq, List.map_map]
    have gen : ∀ l : List (List (Fin 8)), (∀ r ∈ l, r ∈ rows) →
        (((l.map (rootSum (spread a 28) ∘ recOf)).sum : ℕ) : ℤ) ≡
          pack (2 ^ 64) 96 (fun k => (l.map fun r => ∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k).sum) [ZMOD (2 ^ 64) ^ (47 + 1)] := fun l => by
      induction l with
      | nil => intro _; simp [pack]
      | cons r l ih =>
        intro hl
        have e : pack (2 ^ 64) 96 (fun k => ((r :: l).map fun r => ∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k).sum) =
            pack (2 ^ 64) 96 (fun k => ∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k) +
              pack (2 ^ 64) 96 (fun k => (l.map fun r => ∑ i, ∑ j, W i j * conv 48 (A r i) (A r j) k).sum) := by
          simp only [pack, List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
        rw [e, List.map_cons, List.sum_cons]
        push_cast
        exact (one r (hl r (by simp))).add (by simpa using ih fun r' h' => hl r' (by simp [h']))
    exact gen rows fun _ h => h
  have mid := entry_neg (by norm_num) (by norm_num) bound cong (negative_spec neg)
  have val : score (F G) (univ.image e) = s 47 := by
    rw [score_image _ he, score_rows]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (W i j * ·) (dot_eq inv G he hr i j)
  rw [val]
  exact mid

end N46
