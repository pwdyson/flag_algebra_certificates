import N113.NineCompl
import N113.Neg72

/-!
# The checker for windows on nine vertices, and why it is right

Squares with five roots and tails of two; a flag's vector is found from its 21-bit code: root bits -> a row of 2,048 labels, tail bits -> the label,
label -> the packed vector (32 digits of 72 bits). The checker is a function of the two tables, so that several certificates can use it.
Host 400: weights 154056, 393, 2 for tails that share 0, 1, 2 vertices. Written by `gen/scoren72.py`.
-/

namespace N113.Nine400

open N113.Nine hiding vecL vecR quad rootSum all check Good okLeaf okTree okLeaf_spec okTree_get okTree_spec vecC vecC_inv vecR_eq ent Fv Fv_eq w17 Wt sc_image sc_rows quad_eq all_eq rep score_neg exists_window

open Finset
open N46 (Tree Rec force force_eq HoldsN)

/-- The packed vector of a label: sixteen in one leaf. -/
def vecL (vt : Tree) (l : Nat) : Nat :=
  Nat.land (Nat.shiftRight (vt.get (Nat.shiftRight l 4)) (Nat.mul 2304 (Nat.land l 15))) (Nat.sub (Nat.pow 2 2304) 1)

/-- The vector of the code `c`, `T` its row of labels. -/
def vecR (vt : Tree) (T c : Nat) : Nat := force (dg T (Nat.shiftRight c 10)) (vecL vt)

def quad (x0 x1 x2 x3 x4 x5 : Nat) : Nat :=
  force (Nat.add x0 x5) fun y0 => force (Nat.add x1 x4) fun y1 => force (Nat.add x2 x3) fun y2 =>
    Nat.add (Nat.mul 2 (Nat.add (Nat.add (Nat.mul y0 y0) (Nat.mul y1 y1)) (Nat.mul y2 y2)))
      (Nat.add (Nat.mul 308108 (Nat.add (Nat.add (Nat.mul x0 x5) (Nat.mul x1 x4)) (Nat.mul x2 x3)))
        (Nat.mul 786 (Nat.add (Nat.mul y0 y1) (Nat.mul (Nat.add y0 y1) y2))))

def rootSum (lt vt : Tree) (s : Nat) (r : Rec) : Nat :=
  force (pick s r.g0) fun c0 =>
  force (lt.get (Nat.land c0 1023)) fun T =>
  force (vecR vt T c0) fun x0 =>
  force (vecR vt T (pick s r.g1)) fun x1 =>
  force (vecR vt T (pick s r.g2)) fun x2 =>
  force (vecR vt T (pick s r.g3)) fun x3 =>
  force (vecR vt T (pick s r.g4)) fun x4 =>
  force (vecR vt T (pick s r.g5)) fun x5 => quad x0 x1 x2 x3 x4 x5

def all (lt vt : Tree) (s : Nat) : List Rec → Nat → Nat
  | [], acc => acc
  | r :: rs, acc => force (Nat.add acc (rootSum lt vt s r)) fun acc => all lt vt s rs acc

/-- The window with the pairs `a` has a negative score. -/
def check (lt vt : Tree) (a : Nat) : Bool :=
  force (spread a 36) fun s => force (all lt vt s sched 0) fun z => neg72 z

/-! ## The vectors -/

variable {V : Type*}

/-- The tables are good: labels do not depend on the order of a flag, every vector has 32 digits of size at most `2^19` and is a palindrome. -/
structure Good (lt vt : Tree) : Prop where
  inv : ∀ r < 1024, rowOk lt r = true
  ok : ∀ l, okVec 72 32 524288 (vecL vt l) = true

/-- The kernel check of the vectors: every leaf holds sixteen of the right form. -/
def okLeaf (t : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (Nat.land (Nat.shiftRight t (Nat.mul 2304 n)) (Nat.sub (Nat.pow 2 2304) 1)) (fun x => okVec 72 32 524288 x) && okLeaf t n

def okTree : Tree → Bool
  | .leaf t => okLeaf t 16
  | .node a b => okTree a && okTree b

theorem okLeaf_spec {t n : ℕ} (h : okLeaf t n = true) :
    ∀ i < n, okVec 72 32 524288 (Nat.land (Nat.shiftRight t (Nat.mul 2304 i)) (Nat.sub (Nat.pow 2 2304) 1)) = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [okLeaf, force_eq, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · exact h.1

theorem okTree_get {vt : Tree} (h : okTree vt = true) (i : ℕ) : okLeaf (vt.get i) 16 = true := by
  induction vt generalizing i with
  | leaf t => exact h
  | node a b iha ihb =>
    rw [okTree, Bool.and_eq_true] at h
    rw [Tree.get]
    cases Nat.beq (Nat.land i 1) 0
    · exact ihb h.2 _
    · exact iha h.1 _

theorem okTree_spec {vt : Tree} (h : okTree vt = true) (l : ℕ) : okVec 72 32 524288 (vecL vt l) = true := by
  have e : Nat.land l 15 = l % 16 := Nat.and_two_pow_sub_one_eq_mod l 4
  exact okLeaf_spec (okTree_get h _) _ (by rw [e]; exact Nat.mod_lt _ (by norm_num))

/-- The vector of a code. -/
def vecC(lt vt : Tree) (c : ℕ) : ℕ := vecL vt (labelN lt c)

theorem vecC_inv {lt vt : Tree} (g : Good lt vt) : ∀ c < 2 ^ 21, ∀ k, vecC lt vt (mv k c % 2 ^ 21) = vecC lt vt c := fun c hc k => by
  unfold vecC; rw [label_inv g.inv c hc k]

theorem vecR_eq (lt vt : Tree) {c c0 : ℕ} (h : c % 1024 = c0 % 1024) : vecR vt (lt.get (Nat.land c0 1023)) c = vecC lt vt c := by
  have e : Nat.land c0 1023 = c0 % 1024 := Nat.and_two_pow_sub_one_eq_mod c0 10
  have s : Nat.shiftRight c 10 = c / 1024 := Nat.shiftRight_eq_div_pow c 10
  rw [vecR, force_eq, e, s, ← h]; rfl

abbrev ent (x i : ℕ) : ℤ := entry 72 32 524288 x i

open scoped Classical in
noncomputable def Fv (lt vt : Tree) (G : SimpleGraph V) (R P : Finset V) (i : Fin 32) : ℤ :=
  if h : ∃ e : Fin 7 → V, Lists e R P then ent (vecC lt vt (code G h.choose)) i else 0

theorem Fv_eq {lt vt : Tree} (g : Good lt vt) (G : SimpleGraph V) {e : Fin 7 → V} {R P : Finset V} (h : Lists e R P) (i : Fin 32) :
    Fv lt vt G R P i = ent (vecC lt vt (code G e)) i := by
  have ex : ∃ e : Fin 7 → V, Lists e R P := ⟨e, h⟩
  rw [Fv, dif_pos ex, Lists.code_eq (vecC_inv g) G h ex.choose_spec]

/-- The weights for tails that share 0, 1, 2 vertices. -/
def w400 (j : ℕ) : ℤ := if j = 0 then 154056 else if j = 1 then 393 else 2

/-- The weight of a pair of tails of a row. -/
def Wt (i j : Fin 6) : ℤ := if i = j then w400 2 else if i.val + j.val = 5 then w400 0 else w400 1

theorem sc_image {ι : Type*} [Fintype ι] [DecidableEq V] (k l : ℕ) (w : ℕ → ℤ) (F : Finset V → Finset V → ι → ℤ) {e : Fin 9 → V}
    (he : Function.Injective e) : sc k l w F (univ.image e) = sc k l w (fun R P => F (R.image e) (P.image e)) univ := by
  have inj := image_injective he
  have ps : ∀ (s : Finset (Fin 9)) (n : ℕ), (s.image e).powersetCard n = (s.powersetCard n).image (image e) := fun s n => by
    ext t
    simp only [mem_powersetCard, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨u, hu, rfl⟩ := subset_image_iff.1 h1
      exact ⟨u, ⟨by exact_mod_cast hu, by rwa [card_image_of_injective _ he] at h2⟩, rfl⟩
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨image_subset_image h1, by rw [card_image_of_injective _ he, h2]⟩
  unfold sc
  rw [ps, sum_image inj.injOn]
  refine sum_congr rfl fun R _ => ?_
  rw [← image_sdiff _ _ he, ps, sum_image inj.injOn]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_image inj.injOn]
  refine sum_congr rfl fun Q _ => ?_
  rw [← image_inter _ _ he, card_image_of_injective _ he]

theorem sc_rows {ι : Type*} [Fintype ι] (F : Finset (Fin 9) → Finset (Fin 9) → ι → ℤ) :
    sc 5 2 w400 F univ = (rows.map fun r => ∑ i, ∑ j, Wt i j * ∑ t, F (Rset r) (Pset r i) t * F (Rset r) (Pset r j) t).sum := by
  unfold sc
  rw [rows_all, List.sum_toFinset _ rows_nodup, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  simp only [Function.comp]
  have inj : Set.InjOn (Pset r) (univ : Finset (Fin 6)) := fun i _ j _ h => tails_inj r hr i j h
  rw [tails_all r hr, sum_image inj]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  unfold Wt
  rw [inter_card r hr i j]
  split_ifs <;> rfl

/-! ## The link -/

theorem quad_eq (x : Fin 6 → ℕ) :
    ((quad (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) : ℕ) : ℤ) = ∑ i, ∑ j, Wt i j * ((x i : ℤ) * x j) := by
  simp only [quad, force_eq, Nat.add_eq, Nat.mul_eq, Fin.sum_univ_six, Wt, w400]
  push_cast
  simp (decide := true) only [if_true, if_false]
  ring

theorem all_eq (lt vt : Tree) (s : ℕ) (l : List Rec) (acc : ℕ) : all lt vt s l acc = acc + (l.map (rootSum lt vt s)).sum := by
  induction l generalizing acc with
  | nil => rfl
  | cons r l ih => rw [all, force_eq, ih, List.map_cons, List.sum_cons, ← add_assoc]; rfl

variable [DecidableEq V] {G : SimpleGraph V} {e : Fin 9 → V} {a : ℕ} {lt vt : Tree}

theorem rep (g : Good lt vt) (he : Function.Injective e) (h : HoldsN G e a) :
    Rep 72 32 ((sched.map (rootSum lt vt (spread a 36))).sum : ℕ) (126 * (933780 * (32 * (524288 * 524288))))
      (sc 5 2 w400 (Fv lt vt G) (univ.image e)) := by
  rw [sc_image 5 2 w400 _ he, sc_rows, sched_eq, List.map_map]
  have one : ∀ r ∈ rows, Rep 72 32 ((rootSum lt vt (spread a 36) (recOf r) : ℕ) : ℤ) (933780 * (32 * (524288 * 524288)))
      (∑ i, ∑ j, Wt i j * ∑ t, Fv lt vt G ((Rset r).image e) ((Pset r i).image e) t * Fv lt vt G ((Rset r).image e) ((Pset r j).image e) t) := by
    intro r hr
    let X : Fin 6 → ℕ := fun k => vecC lt vt (code G (e ∘ flag r k))
    have q : ((rootSum lt vt (spread a 36) (recOf r) : ℕ) : ℤ) = ∑ i, ∑ j, Wt i j * ((X i : ℤ) * X j) := by
      rw [← quad_eq X]
      simp only [rootSum, force_eq, recOf, code_flag h hr, X, vecR_eq lt vt (root_eq G e hr _)]
    have wt0 : ∀ i j, 0 ≤ Wt i j := by decide +kernel
    have total : (933780 * (32 * (524288 * 524288)) : ℤ) = ∑ i, ∑ j, Wt i j * ((32 : ℕ) * (((524288 : ℕ) : ℤ) * (524288 : ℕ))) := by
      decide +kernel
    rw [q, total]
    refine Rep.sum _ fun i _ => Rep.sum _ fun j _ => Rep.smul ?_ (wt0 i j)
    have m := Rep.mul (D := 72) (n := 32) (by norm_num) (g.ok (labelN lt (code G (e ∘ flag r i)))) (g.ok (labelN lt (code G (e ∘ flag r j))))
    have s : ∑ t, Fv lt vt G ((Rset r).image e) ((Pset r i).image e) t * Fv lt vt G ((Rset r).image e) ((Pset r j).image e) t =
        ∑ t ∈ range 32, ent (X i) t * ent (X j) t := by
      rw [Finset.sum_range]
      exact sum_congr rfl fun t _ => by rw [Fv_eq g G (lists_flag he hr i), Fv_eq g G (lists_flag he hr j)]
    rw [s]; exact m
  have l := Rep.list rows one
  rw [show (rows.length : ℤ) = 126 by decide +kernel] at l
  have c : (((rows.map (rootSum lt vt (spread a 36) ∘ recOf)).sum : ℕ) : ℤ) =
      (rows.map fun r => ((rootSum lt vt (spread a 36) (recOf r) : ℕ) : ℤ)).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [c]; exact l

/-- An accepted window has a negative score. -/
theorem score_neg (g : Good lt vt) (he : Function.Injective e) (h : HoldsN G e a) (hc : check lt vt a = true) :
    sc 5 2 w400 (Fv lt vt G) (univ.image e) < 0 := by
  rw [check, force_eq, force_eq, all_eq, zero_add] at hc
  exact (rep g he h).neg72 (by norm_num) hc

/-- In a graph on 400 vertices some window on nine vertices has a score that is not negative. -/
theorem exists_window (lt vt : Tree) (H : SimpleGraph (Fin 400)) :
    ∃ U ∈ (univ : Finset (Fin 400)).powersetCard 9, 0 ≤ sc 5 2 w400 (Fv lt vt H) U := by
  have s := Nine.sum_sc_nonneg (V := Fin 400) (N := 400) (k := 5) (l := 2) (w := w400) (L := 154056) (by simp) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (Fv lt vt H)
  by_contra! neg
  have ne : ((univ : Finset (Fin 400)).powersetCard 9).Nonempty := powersetCard_nonempty.2 (by simp)
  exact absurd s (not_le.2 (sum_neg neg ne))

omit [DecidableEq V] in
theorem Fv_compl {lt vt : Tree} (h : ∀ r < 1024, revOk lt r = true) (G : SimpleGraph V) : Fv lt vt Gᶜ = Fv lt vt G := by
  classical
  funext R P i
  unfold Fv
  by_cases ex : ∃ e : Fin 7 → V, Lists e R P
  · rw [dif_pos ex, dif_pos ex, vecC, vecC, label_compl h (code_compl G ex.choose_spec.inj)]
  · rw [dif_neg ex, dif_neg ex]

end N113.Nine400
