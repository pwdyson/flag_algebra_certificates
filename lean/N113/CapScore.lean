import N113.Rep
import N113.Phi
import N113.CapInv
import N113.SetScore

/-!
# The cap's checker is right: `check a = true` gives a negative window score

`Fsix`, `Ffour`: the vectors of a root set and a tail; `S18 G U`: the score of a window `U`.
-/

namespace N113

open Finset
open N46 (HoldsN rows Rset Pset flag W recOf sched sched_eq rows_all rows_nodup tails_inj tails_all inter_card Lists code gen words words_all
  code_gen code_lt force_eq mv lists_flag code_flag root_eq place)

variable {V : Type*}

theorem sc_image {ι : Type*} [Fintype ι] [DecidableEq V] (k l : ℕ) (w : ℕ → ℤ) (F : Finset V → Finset V → ι → ℤ) {e : Fin 8 → V}
    (he : Function.Injective e) : sc k l w F (univ.image e) = sc k l w (fun R P => F (R.image e) (P.image e)) univ := by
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
  unfold sc
  rw [ps, sum_image inj.injOn]
  refine sum_congr rfl fun R _ => ?_
  rw [← image_sdiff _ _ he, ps, sum_image inj.injOn]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_image inj.injOn]
  refine sum_congr rfl fun Q _ => ?_
  rw [← image_inter _ _ he, card_image_of_injective _ he]

/-! ## Four roots -/

/-- The weight of a pair of tails of a row, from the weights by overlap. -/
def Wt (w : ℕ → ℤ) (i j : Fin 6) : ℤ := if i = j then w 2 else if i.val + j.val = 5 then w 0 else w 1

theorem sc_rows {ι : Type*} [Fintype ι] (w : ℕ → ℤ) (F : Finset (Fin 8) → Finset (Fin 8) → ι → ℤ) :
    sc 4 2 w F univ = (rows.map fun r => ∑ i, ∑ j, Wt w i j * ∑ t, F (Rset r) (Pset r i) t * F (Rset r) (Pset r j) t).sum := by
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

/-! ## Six roots -/

def outF : List (Fin 8 × Fin 8) := [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)]

def Rs (p : Fin 8 × Fin 8) : Finset (Fin 8) := univ \ {p.1, p.2}

theorem outF_nodup : (outF.map Rs).Nodup := by decide +kernel
theorem outF_all : (univ : Finset (Fin 8)).powersetCard 6 = (outF.map Rs).toFinset := by decide +kernel
theorem outF_ne : ∀ p ∈ outF, p.1 ≠ p.2 := by decide +kernel
theorem outF_tails : ∀ p ∈ outF, (univ \ Rs p).powersetCard 1 = {{p.1}, {p.2}} := by decide +kernel
theorem outF_union : ∀ p ∈ outF, Rs p ∪ {p.1} = univ.erase p.2 ∧ Rs p ∪ {p.2} = univ.erase p.1 := by decide +kernel

theorem sc_out {ι : Type*} [Fintype ι] (w : ℕ → ℤ) (F : Finset (Fin 8) → Finset (Fin 8) → ι → ℤ) :
    sc 6 1 w F univ = (outF.map fun p => w 1 * ((∑ t, F (Rs p) {p.1} t * F (Rs p) {p.1} t) + ∑ t, F (Rs p) {p.2} t * F (Rs p) {p.2} t) +
      2 * w 0 * ∑ t, F (Rs p) {p.1} t * F (Rs p) {p.2} t).sum := by
  unfold sc
  rw [outF_all, List.sum_toFinset _ outF_nodup, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have ne := outF_ne p hp
  have ns : ({p.1} : Finset (Fin 8)) ≠ {p.2} := fun h => ne (singleton_injective h)
  simp only [Function.comp]
  rw [outF_tails p hp, sum_pair ns, sum_pair ns, sum_pair ns]
  have i1 : (({p.1} : Finset (Fin 8)) ∩ {p.2}).card = 0 := by rw [singleton_inter_of_notMem (by simpa using ne)]; rfl
  have i2 : (({p.2} : Finset (Fin 8)) ∩ {p.1}).card = 0 := by rw [singleton_inter_of_notMem (by simpa using ne.symm)]; rfl
  rw [i1, i2, inter_self, inter_self, card_singleton, card_singleton]
  have c : ∑ t, F (Rs p) {p.2} t * F (Rs p) {p.1} t = ∑ t, F (Rs p) {p.1} t * F (Rs p) {p.2} t := sum_congr rfl fun t _ => mul_comm _ _
  rw [c]; ring

theorem set_one : ∀ x : Fin 8, setOf (Nat.shiftLeft 1 x) = {x} := by decide +kernel
theorem set_but : ∀ x : Fin 8, setOf (Nat.sub 255 (Nat.shiftLeft 1 x)) = univ.erase x := by decide +kernel

namespace Cap

/-! ## The vectors -/

theorem vec4N_order (G : SimpleGraph V) (p : Equiv.Perm (Fin 6)) (hp : ∀ i, (p i).val < 4 ↔ i.val < 4) (e : Fin 6 → V) :
    vec4N (code G (e ∘ p)) = vec4N (code G e) := by
  obtain ⟨w, -, rfl⟩ := words_all p hp
  clear hp
  induction w generalizing e with
  | nil => rfl
  | cons k w ih =>
    have : e ∘ ((k :: w).map gen).prod = (e ∘ gen k) ∘ (w.map gen).prod := by
      rw [List.map_cons, List.prod_cons]; rfl
    rw [this, ih, code_gen, inv _ (code_lt G e)]

theorem vec4N_lists (G : SimpleGraph V) {e e' : Fin 6 → V} {R P : Finset V} (h : Lists e R P) (h' : Lists e' R P) :
    vec4N (code G e') = vec4N (code G e) := by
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
  exact vec4N_order G q h2 e

abbrev ent (x i : ℕ) : ℤ := entry 64 32 1048576 x i

open scoped Classical in
noncomputable def Ffour (G : SimpleGraph V) (R P : Finset V) (i : Fin 32) : ℤ :=
  if h : ∃ e : Fin 6 → V, Lists e R P then ent (vec4N (code G h.choose)) i else 0

theorem Ffour_eq (G : SimpleGraph V) {e : Fin 6 → V} {R P : Finset V} (h : Lists e R P) (i : Fin 32) :
    Ffour G R P i = ent (vec4N (code G e)) i := by
  have ex : ∃ e : Fin 6 → V, Lists e R P := ⟨e, h⟩
  rw [Ffour, dif_pos ex, vec4N_lists G h ex.choose_spec]

noncomputable def Fsix [DecidableEq V] (G : SimpleGraph V) (R P : Finset V) (i : Fin 32) : ℤ := ent (vec6.get (Phi G (R ∪ P) P)) i

/-- The weights for tails that share 0, 1, 2 vertices. -/
def w18 (j : ℕ) : ℤ := if j = 0 then 66 else if j = 1 then 6 else 1

noncomputable def S18 [DecidableEq V] (G : SimpleGraph V) (U : Finset V) : ℤ :=
  sc 4 2 w18 (Ffour G) U + sc 6 1 w18 (Fsix G) U

/-! ## The link -/

theorem quad_eq (x : Fin 6 → ℕ) :
    ((quad (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) : ℕ) : ℤ) = ∑ i, ∑ j, Wt w18 i j * ((x i : ℤ) * x j) := by
  simp only [quad, force_eq, Nat.add_eq, Nat.mul_eq, Fin.sum_univ_six, Wt, w18]
  push_cast
  simp (decide := true) only [if_true, if_false]
  ring

theorem all4_eq (s : ℕ) (l : List N46.Rec) (acc : ℕ) : all4 s l acc = acc + (l.map (sum4 s)).sum := by
  induction l generalizing acc with
  | nil => rfl
  | cons r l ih => rw [all4, force_eq, ih, List.map_cons, List.sum_cons, ← add_assoc]; rfl

theorem all6_eq (A : ℕ) (l : List (ℕ × ℕ)) (acc : ℕ) : all6 A l acc = acc + (l.map fun p => sum6 A p.1 p.2).sum := by
  induction l generalizing acc with
  | nil => rfl
  | cons p l ih => rw [all6, force_eq, ih, List.map_cons, List.sum_cons, ← add_assoc]; rfl

theorem outside_eq : outside = outF.map fun p => (p.1.val, p.2.val) := by decide +kernel

variable [DecidableEq V] {G : SimpleGraph V} {e : Fin 8 → V} {a : ℕ}

theorem rep4 (he : Function.Injective e) (h : HoldsN G e a) :
    Rep 64 32 ((sched.map (sum4 (N46.spread a 28))).sum : ℕ) (70 * (546 * (32 * (1048576 * 1048576)))) (sc 4 2 w18 (Ffour G) (univ.image e)) := by
  rw [sc_image 4 2 w18 _ he, sc_rows, sched_eq, List.map_map]
  have one : ∀ r ∈ rows, Rep 64 32 ((sum4 (N46.spread a 28) (recOf r) : ℕ) : ℤ) (546 * (32 * (1048576 * 1048576)))
      (∑ i, ∑ j, Wt w18 i j * ∑ t, Ffour G ((Rset r).image e) ((Pset r i).image e) t * Ffour G ((Rset r).image e) ((Pset r j).image e) t) := by
    intro r hr
    let X : Fin 6 → ℕ := fun k => vec4N (code G (e ∘ flag r k))
    have q : ((sum4 (N46.spread a 28) (recOf r) : ℕ) : ℤ) = ∑ i, ∑ j, Wt w18 i j * ((X i : ℤ) * X j) := by
      rw [← quad_eq X]
      simp only [sum4, force_eq, recOf, code_flag h hr, X, vec4N, root_eq G e hr]
    have wt0 : ∀ i j, 0 ≤ Wt w18 i j := by decide +kernel
    have total : (546 * (32 * (1048576 * 1048576)) : ℤ) = ∑ i, ∑ j, Wt w18 i j * ((32 : ℕ) * (((1048576 : ℕ) : ℤ) * (1048576 : ℕ))) := by
      decide +kernel
    rw [q, total]
    refine Rep.sum _ fun i _ => Rep.sum _ fun j _ => Rep.smul ?_ (wt0 i j)
    have m := Rep.mul (D := 64) (n := 32) (by norm_num) (ok_vec4N (code G (e ∘ flag r i))) (ok_vec4N (code G (e ∘ flag r j)))
    have s : ∑ t, Ffour G ((Rset r).image e) ((Pset r i).image e) t * Ffour G ((Rset r).image e) ((Pset r j).image e) t =
        ∑ t ∈ range 32, ent (X i) t * ent (X j) t := by
      rw [Finset.sum_range]
      exact sum_congr rfl fun t _ => by rw [Ffour_eq G (lists_flag he hr i), Ffour_eq G (lists_flag he hr j)]
    rw [s]; exact m
  have l := Rep.list rows one
  rw [show (rows.length : ℤ) = 70 by decide +kernel] at l
  have c : (((rows.map (sum4 (N46.spread a 28) ∘ recOf)).sum : ℕ) : ℤ) = (rows.map fun r => ((sum4 (N46.spread a 28) (recOf r) : ℕ) : ℤ)).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [c]; exact l

theorem rep6 (he : Function.Injective e) (h : HoldsN G e a) :
    Rep 64 32 ((outside.map fun p => sum6 (adj a 8) p.1 p.2).sum : ℕ) (28 * (144 * (32 * (1048576 * 1048576)))) (sc 6 1 w18 (Fsix G) (univ.image e)) := by
  rw [sc_image 6 1 w18 _ he, sc_out, outside_eq, List.map_map]
  have h' : HoldsN (G.comap e) id a := h
  have one : ∀ p ∈ outF, Rep 64 32 ((sum6 (adj a 8) p.1 p.2 : ℕ) : ℤ) (144 * (32 * (1048576 * 1048576)))
      (w18 1 * ((∑ t, Fsix G ((Rs p).image e) (({p.1} : Finset (Fin 8)).image e) t * Fsix G ((Rs p).image e) (({p.1} : Finset (Fin 8)).image e) t) +
        ∑ t, Fsix G ((Rs p).image e) (({p.2} : Finset (Fin 8)).image e) t * Fsix G ((Rs p).image e) (({p.2} : Finset (Fin 8)).image e) t) +
      2 * w18 0 * ∑ t, Fsix G ((Rs p).image e) (({p.1} : Finset (Fin 8)).image e) t * Fsix G ((Rs p).image e) (({p.2} : Finset (Fin 8)).image e) t) := by
    intro p hp
    obtain ⟨u1, u2⟩ := outF_union p hp
    let x := vec6.get (phi (adj a 8) (Nat.sub 255 (Nat.shiftLeft 1 p.2)) (Nat.shiftLeft 1 p.1))
    let y := vec6.get (phi (adj a 8) (Nat.sub 255 (Nat.shiftLeft 1 p.1)) (Nat.shiftLeft 1 p.2))
    have q : ((sum6 (adj a 8) p.1 p.2 : ℕ) : ℤ) = 6 * ((x : ℤ) * x + (y : ℤ) * y) + 132 * ((x : ℤ) * y) := by
      simp only [sum6, force_eq, Nat.add_eq, Nat.mul_eq]
      push_cast; rfl
    have f1 : ∀ t : Fin 32, Fsix G ((Rs p).image e) (({p.1} : Finset (Fin 8)).image e) t = ent x t := fun t => by
      rw [Fsix, ← image_union, Phi_image G he, u1, ← set_one, ← set_but, ← phi_eq h']
    have f2 : ∀ t : Fin 32, Fsix G ((Rs p).image e) (({p.2} : Finset (Fin 8)).image e) t = ent y t := fun t => by
      rw [Fsix, ← image_union, Phi_image G he, u2, ← set_one, ← set_but, ← phi_eq h']
    simp only [f1, f2]
    have r : ∀ x y : ℕ, okVec 64 32 1048576 x = true → okVec 64 32 1048576 y = true →
        Rep 64 32 ((x : ℤ) * y) ((32 : ℕ) * (((1048576 : ℕ) : ℤ) * (1048576 : ℕ))) (∑ t : Fin 32, ent x t * ent y t) := fun x y hx hy => by
      rw [← Finset.sum_range fun t => ent x t * ent y t]; exact Rep.mul (by norm_num) hx hy
    have z := (((r x x (ok_vec6 _) (ok_vec6 _)).add (r y y (ok_vec6 _) (ok_vec6 _))).smul (by norm_num : (0 : ℤ) ≤ 6)).add
      ((r x y (ok_vec6 _) (ok_vec6 _)).smul (by norm_num : (0 : ℤ) ≤ 132))
    rw [q]
    convert z using 1 <;> norm_num [w18]
  have l := Rep.list outF one
  rw [show (outF.length : ℤ) = 28 by decide +kernel] at l
  have c : (((outF.map ((fun p : ℕ × ℕ => sum6 (adj a 8) p.1 p.2) ∘ fun p : Fin 8 × Fin 8 => (p.1.val, p.2.val))).sum : ℕ) : ℤ) =
      (outF.map fun p => ((sum6 (adj a 8) p.1 p.2 : ℕ) : ℤ)).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [c]; exact l

/-- An accepted window has a negative score. -/
theorem score_neg (he : Function.Injective e) (h : HoldsN G e a) (hc : check a = true) : S18 G (univ.image e) < 0 := by
  rw [check, force_eq] at hc
  have t : total a = (sched.map (sum4 (N46.spread a 28))).sum + (outside.map fun p => sum6 (adj a 8) p.1 p.2).sum := by
    rw [total, force_eq, force_eq, force_eq, all6_eq, all4_eq, zero_add]
  have r := (rep4 he h).add (rep6 he h)
  rw [← Nat.cast_add, ← t] at r
  exact r.neg (by norm_num) (by norm_num) (by norm_num) hc

end Cap

end N113
