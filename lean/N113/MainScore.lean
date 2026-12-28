import N113.MainCaps
import N113.MainInv
import N113.Rep
import N113.Coverage
import N113.CapScore

/-!
# The main checker is right: `check a = true` gives a negative window score

The score of a window is `side` of the graph plus `side` of its complement (`N113/MainLogic.lean`).
-/

namespace N113

open Finset
open N46 (HoldsN rows Rset Pset flag recOf sched sched_eq Lists code gen words_all code_gen code_lt force_eq lists_flag code_flag root_eq pack)

variable {V : Type*}

/-! ## The middle digit -/

variable {D n : ℕ}

/-- A number shifted to the middle digit. -/
theorem Rep.mid {X : ℕ} {C S : ℤ} (hn : 0 < n) (h : (X : ℤ) ≡ S [ZMOD 2 ^ D]) (b : |S| ≤ C) :
    Rep D n ((Nat.shiftLeft X (D * (n - 1)) : ℕ) : ℤ) C S := by
  refine ⟨fun k => if k = n - 1 then S else 0, fun k => ?_, ?_, by dsimp only; rw [if_pos rfl]⟩
  · dsimp only; split_ifs
    · exact b
    · simpa using (abs_nonneg S).trans b
  · have e : pack ((2 : ℤ) ^ D) (2 * n) (fun k => if k = n - 1 then S else 0) = S * (2 ^ D) ^ (n - 1) := by
      simp only [pack, ite_mul, zero_mul]
      rw [sum_ite_eq' (range (2 * n)) (n - 1), if_pos (mem_range.2 (by omega))]
    have x : ((Nat.shiftLeft X (D * (n - 1)) : ℕ) : ℤ) = X * (2 ^ D) ^ (n - 1) := by
      rw [show Nat.shiftLeft X (D * (n - 1)) = X * 2 ^ (D * (n - 1)) from Nat.shiftLeft_eq _ _, pow_mul]
      push_cast; rfl
    have m : ((2 : ℤ) ^ D) ^ n = 2 ^ D * (2 ^ D) ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e, x, m]
    exact h.mul_right'

theorem Rep.mono {T C C' S : ℤ} (h : Rep D n T C S) (c : C ≤ C') : Rep D n T C' S := by
  obtain ⟨s, b, e, m⟩ := h
  exact ⟨s, fun k => (b k).trans c, e, m⟩

theorem Rep.negT {t z : ℕ} {C S : ℤ} (hD : t + 1 ≤ D) (hn : 0 < n) (h : Rep D n z C S) (hC : C ≤ 2 ^ t - 2)
    (T : Nat.blt (Nat.shiftLeft (Nat.pow 2 t) (D * (n - 1))) (Nat.land (Nat.add z (Nat.shiftLeft 1 (D * (n - 1)))) (Nat.sub (Nat.pow 2 (D * n)) 1)) = true) :
    S < 0 := by
  obtain ⟨s, b, c, rfl⟩ := h
  have key : 2 ^ t * 2 ^ (D * (n - 1)) < (z + 2 ^ (D * (n - 1))) % 2 ^ (D * n) := by
    have T := Nat.le_of_ble_eq_true T
    rw [N46.land_pred] at T
    have e1 : Nat.shiftLeft (Nat.pow 2 t) (D * (n - 1)) = 2 ^ t * 2 ^ (D * (n - 1)) := Nat.shiftLeft_eq _ _
    have e2 : Nat.shiftLeft 1 (D * (n - 1)) = 2 ^ (D * (n - 1)) := (Nat.shiftLeft_eq _ _).trans (one_mul _)
    rw [e1, e2] at T
    exact T
  have n1 : n - 1 + 1 = n := by omega
  have big : (2 : ℤ) ^ t - 2 + 2 < 2 ^ D := by
    rw [sub_add_cancel]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
  refine N46.entry_neg (B := 2 ^ D) (C := 2 ^ t - 2) (z := z) (n := 2 * n) (m := n - 1) big (by omega) (fun i => (b i).trans hC) ?_ ?_
  · rw [n1]; exact c
  · rw [n1, sub_add_cancel, ← pow_mul, ← pow_mul]
    exact_mod_cast key

namespace Main

theorem mid_eq : mid = 72 * (64 - 1) := by decide +kernel

theorem neg_of_rep {z : ℕ} {C S : ℤ} (h : Rep 72 64 z C S) (hC : C ≤ 2 ^ 70 - 2) (t : negative z = true) : S < 0 := by
  have g : ∀ b m : ℕ, b = 72 * 64 → m = 72 * (64 - 1) → negT b m 70 z = true → S < 0 := by
    rintro _ _ rfl rfl T
    exact h.negT (by norm_num) (by norm_num) hC T
  unfold negative at t
  exact g 4608 mid (by norm_num) mid_eq t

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

abbrev ent (x i : ℕ) : ℤ := entry 72 64 1048576 x i

open scoped Classical in
noncomputable def Ffour (G : SimpleGraph V) (R P : Finset V) (i : Fin 64) : ℤ :=
  if h : ∃ e : Fin 6 → V, Lists e R P then ent (vec4N (code G h.choose)) i else 0

theorem Ffour_eq (G : SimpleGraph V) {e : Fin 6 → V} {R P : Finset V} (h : Lists e R P) (i : Fin 64) :
    Ffour G R P i = ent (vec4N (code G e)) i := by
  have ex : ∃ e : Fin 6 → V, Lists e R P := ⟨e, h⟩
  rw [Ffour, dif_pos ex, vec4N_lists G h ex.choose_spec]

noncomputable def Fsix [DecidableEq V] (G : SimpleGraph V) (R P : Finset V) (i : Fin 64) : ℤ := ent (vec6.get (Phi G (R ∪ P) P)) i

def wM (j : ℕ) : ℤ := if j = 0 then w0 else if j = 1 then w1 else w2

/-! ## The link -/

theorem quad_eq (x : Fin 6 → ℕ) :
    ((quad (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) : ℕ) : ℤ) = ∑ i, ∑ j, Wt wM i j * ((x i : ℤ) * x j) := by
  have s : ((Nat.sub (Nat.mul 2 w0) (Nat.mul 2 w2) : ℕ) : ℤ) = 2 * w0 - 2 * w2 := by decide +kernel
  have m : ((Nat.mul 2 w1 : ℕ) : ℤ) = 2 * w1 := by decide +kernel
  generalize hs : Nat.sub (Nat.mul 2 w0) (Nat.mul 2 w2) = c at s
  generalize hm : Nat.mul 2 w1 = d at m
  simp only [quad, force_eq, hs, hm]
  simp only [Nat.add_eq, Nat.mul_eq, Fin.sum_univ_six, Wt, wM]
  push_cast
  rw [s, m]
  simp (decide := true) only [if_true, if_false]
  ring

theorem vecAt_zero (l : ℕ) : vecAt 0 l = 0 := by
  have g : ∀ s m : ℕ, Nat.land (Nat.shiftRight 0 s) m = 0 := fun s m => by
    rw [show Nat.shiftRight 0 s = 0 from Nat.zero_shiftRight _]
    exact Nat.zero_and _
  exact g _ _

theorem sum4_quad (s : ℕ) (r : N46.Rec) : sum4 s r =
    quad (vecAt (vec4.get (Nat.land (N46.pick s r.g0) 63)) (label (N46.pick s r.g0))) (vecAt (vec4.get (Nat.land (N46.pick s r.g0) 63)) (label (N46.pick s r.g1)))
      (vecAt (vec4.get (Nat.land (N46.pick s r.g0) 63)) (label (N46.pick s r.g2))) (vecAt (vec4.get (Nat.land (N46.pick s r.g0) 63)) (label (N46.pick s r.g3)))
      (vecAt (vec4.get (Nat.land (N46.pick s r.g0) 63)) (label (N46.pick s r.g4))) (vecAt (vec4.get (Nat.land (N46.pick s r.g0) 63)) (label (N46.pick s r.g5))) := by
  simp only [sum4, force_eq]
  generalize vec4.get (Nat.land (N46.pick s r.g0) 63) = t
  rw [beq_zero]
  by_cases h : t = 0
  · rw [if_pos h, h]
    simp only [vecAt_zero]
    simp only [quad, force_eq, Nat.add_eq, Nat.mul_eq, Nat.mul_zero, Nat.add_zero]
  · rw [if_neg h]

theorem all4_eq (s : ℕ) (l : List N46.Rec) (acc : ℕ) : all4 s l acc = acc + (l.map (sum4 s)).sum := by
  induction l generalizing acc with
  | nil => rfl
  | cons r l ih => rw [all4, force_eq, ih, List.map_cons, List.sum_cons, ← add_assoc]; rfl

theorem all6_eq (A : ℕ) (l : List (ℕ × ℕ)) (acc : ℕ) : all6 A l acc = acc + (l.map fun p => sum6 A p.1 p.2).sum := by
  induction l generalizing acc with
  | nil => rfl
  | cons p l ih => rw [all6, force_eq, ih, List.map_cons, List.sum_cons, ← add_assoc]; rfl

variable [DecidableEq V] {G : SimpleGraph V} {e : Fin 8 → V} {a : ℕ}

/-- Bounds for the squares on four and on six roots. -/
def b4 : ℤ := 70 * ((6 * w0 + 24 * w1 + 6 * w2) * (64 * (1048576 * 1048576)))
def b6 : ℤ := 28 * ((2 * w0 + 2 * w1) * (64 * (1048576 * 1048576)))

theorem rep4 (he : Function.Injective e) (h : HoldsN G e a) :
    Rep 72 64 ((sched.map (sum4 (N46.spread a 28))).sum : ℕ) b4 (sc 4 2 wM (Ffour G) (univ.image e)) := by
  rw [sc_image 4 2 wM _ he, sc_rows, sched_eq, List.map_map]
  have one : ∀ r ∈ rows, Rep 72 64 ((sum4 (N46.spread a 28) (recOf r) : ℕ) : ℤ) ((6 * w0 + 24 * w1 + 6 * w2) * (64 * (1048576 * 1048576)))
      (∑ i, ∑ j, Wt wM i j * ∑ t, Ffour G ((Rset r).image e) ((Pset r i).image e) t * Ffour G ((Rset r).image e) ((Pset r j).image e) t) := by
    intro r hr
    let X : Fin 6 → ℕ := fun k => vec4N (code G (e ∘ flag r k))
    have q : ((sum4 (N46.spread a 28) (recOf r) : ℕ) : ℤ) = ∑ i, ∑ j, Wt wM i j * ((X i : ℤ) * X j) := by
      rw [← quad_eq X, sum4_quad]
      simp only [recOf, code_flag h hr, X, vec4N, root_eq G e hr]
    have wt0 : ∀ i j, 0 ≤ Wt wM i j := by decide +kernel
    have total : ((6 * w0 + 24 * w1 + 6 * w2) * (64 * (1048576 * 1048576)) : ℤ) =
        ∑ i, ∑ j, Wt wM i j * ((64 : ℕ) * (((1048576 : ℕ) : ℤ) * (1048576 : ℕ))) := by
      decide +kernel
    rw [q, total]
    refine Rep.sum _ fun i _ => Rep.sum _ fun j _ => Rep.smul ?_ (wt0 i j)
    have m := Rep.mul (D := 72) (n := 64) (by norm_num) (ok_vec4N (code G (e ∘ flag r i))) (ok_vec4N (code G (e ∘ flag r j)))
    have s : ∑ t, Ffour G ((Rset r).image e) ((Pset r i).image e) t * Ffour G ((Rset r).image e) ((Pset r j).image e) t =
        ∑ t ∈ range 64, ent (X i) t * ent (X j) t := by
      rw [Finset.sum_range]
      exact sum_congr rfl fun t _ => by rw [Ffour_eq G (lists_flag he hr i), Ffour_eq G (lists_flag he hr j)]
    rw [s]; exact m
  have l := Rep.list rows one
  rw [show (rows.length : ℤ) = 70 by decide +kernel] at l
  have c : (((rows.map (sum4 (N46.spread a 28) ∘ recOf)).sum : ℕ) : ℤ) = (rows.map fun r => ((sum4 (N46.spread a 28) (recOf r) : ℕ) : ℤ)).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [c]; exact l

theorem rep6 (he : Function.Injective e) (h : HoldsN G e a) :
    Rep 72 64 ((Cap.outside.map fun p => sum6 (adj a 8) p.1 p.2).sum : ℕ) b6 (sc 6 1 wM (Fsix G) (univ.image e)) := by
  rw [sc_image 6 1 wM _ he, sc_out, Cap.outside_eq, List.map_map]
  have h' : HoldsN (G.comap e) id a := h
  have p0 : wM 0 = w0 := rfl
  have p1 : wM 1 = w1 := rfl
  have one : ∀ p ∈ outF, Rep 72 64 ((sum6 (adj a 8) p.1 p.2 : ℕ) : ℤ) ((2 * w0 + 2 * w1) * (64 * (1048576 * 1048576)))
      (wM 1 * ((∑ t, Fsix G ((Rs p).image e) (({p.1} : Finset (Fin 8)).image e) t * Fsix G ((Rs p).image e) (({p.1} : Finset (Fin 8)).image e) t) +
        ∑ t, Fsix G ((Rs p).image e) (({p.2} : Finset (Fin 8)).image e) t * Fsix G ((Rs p).image e) (({p.2} : Finset (Fin 8)).image e) t) +
      2 * wM 0 * ∑ t, Fsix G ((Rs p).image e) (({p.1} : Finset (Fin 8)).image e) t * Fsix G ((Rs p).image e) (({p.2} : Finset (Fin 8)).image e) t) := by
    intro p hp
    obtain ⟨u1, u2⟩ := outF_union p hp
    let x := vec6.get (phi (adj a 8) (Nat.sub 255 (Nat.shiftLeft 1 p.2)) (Nat.shiftLeft 1 p.1))
    let y := vec6.get (phi (adj a 8) (Nat.sub 255 (Nat.shiftLeft 1 p.1)) (Nat.shiftLeft 1 p.2))
    have q : ((sum6 (adj a 8) p.1 p.2 : ℕ) : ℤ) = w1 * ((x : ℤ) * x + (y : ℤ) * y) + 2 * w0 * ((x : ℤ) * y) := by
      simp only [sum6, force_eq, Nat.add_eq, Nat.mul_eq]
      push_cast; rfl
    have f1 : ∀ t : Fin 64, Fsix G ((Rs p).image e) (({p.1} : Finset (Fin 8)).image e) t = ent x t := fun t => by
      rw [Fsix, ← image_union, Phi_image G he, u1, ← set_one, ← set_but, ← phi_eq h']
    have f2 : ∀ t : Fin 64, Fsix G ((Rs p).image e) (({p.2} : Finset (Fin 8)).image e) t = ent y t := fun t => by
      rw [Fsix, ← image_union, Phi_image G he, u2, ← set_one, ← set_but, ← phi_eq h']
    simp only [f1, f2]
    have r : ∀ x y : ℕ, okVec 72 64 1048576 x = true → okVec 72 64 1048576 y = true →
        Rep 72 64 ((x : ℤ) * y) (64 * (1048576 * 1048576)) (∑ t : Fin 64, ent x t * ent y t) := fun x y hx hy => by
      rw [← Finset.sum_range fun t => ent x t * ent y t]; exact Rep.mul (by norm_num) hx hy
    have z := (((r x x (ok_vec6 _) (ok_vec6 _)).add (r y y (ok_vec6 _) (ok_vec6 _))).smul (Nat.cast_nonneg w1)).add
      ((r x y (ok_vec6 _) (ok_vec6 _)).smul (c := 2 * (w0 : ℤ)) (by positivity))
    rw [q, p0, p1]
    exact z.mono (le_of_eq (by ring))
  have l := Rep.list outF one
  rw [show (outF.length : ℤ) = 28 by decide +kernel] at l
  have c : (((outF.map ((fun p : ℕ × ℕ => sum6 (adj a 8) p.1 p.2) ∘ fun p : Fin 8 × Fin 8 => (p.1.val, p.2.val))).sum : ℕ) : ℤ) =
      (outF.map fun p => ((sum6 (adj a 8) p.1 p.2 : ℕ) : ℤ)).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [c]; exact l

def bc : ℤ := 8 * (35 * (gmax * (host + 25)))

theorem repC [Fintype V] (he : Function.Injective e) (h : HoldsN G e a) :
    Rep 72 64 ((Nat.shiftLeft (capAll (adj a 8) triples 0) mid : ℕ) : ℤ) bc
      (capScore 3 (Wcap capW.get G) (nonNbr G) 16 ((host : ℤ) - 7) (univ.image e)) := by
  have h' : HoldsN (G.comap e) id a := h
  let f : Fin 8 ↪ V := ⟨e, he⟩
  have m : univ.image e = univ.map f := by rw [map_eq_image]; rfl
  have s := capScore_map f 3 (W := Wcap capW.get G) (W' := Wcap capW.get (G.comap e)) (P := nonNbr G) (P' := nonNbr (G.comap e))
    (fun R S _ => Wcap_map capW.get G f R S) (fun S x => nonNbr_map G f S x) 16 ((host : ℤ) - 7)
  rw [m, s, mid_eq]
  exact Rep.mid (by norm_num) (capAll_eq h') (capScore_le _)

theorem one_eq (a acc : ℕ) : one a acc = acc + ((sched.map (sum4 (N46.spread a 28))).sum + (Cap.outside.map fun p => sum6 (adj a 8) p.1 p.2).sum +
    Nat.shiftLeft (capAll (adj a 8) triples 0) mid) := by
  have g : ∀ s : ℕ, Nat.add (all6 (adj a 8) Cap.outside (all4 (N46.spread a 28) sched acc)) (Nat.shiftLeft (capAll (adj a 8) triples 0) s) =
      acc + ((sched.map (sum4 (N46.spread a 28))).sum + (Cap.outside.map fun p => sum6 (adj a 8) p.1 p.2).sum +
        Nat.shiftLeft (capAll (adj a 8) triples 0) s) := fun s => by
    rw [all4_eq, all6_eq, Nat.add_eq]; omega
  unfold one
  rw [force_eq, force_eq, force_eq, force_eq]
  exact g _

theorem rep_one [Fintype V] (he : Function.Injective e) (h : HoldsN G e a) :
    Rep 72 64 ((one a 0 : ℕ) : ℤ) (b4 + b6 + bc) (side wM Ffour Fsix capW.get 16 ((host : ℤ) - 7) G (univ.image e)) := by
  rw [one_eq, zero_add, Nat.cast_add, Nat.cast_add]
  exact ((rep4 he h).add (rep6 he h)).add (repC he h)

theorem bounds : b4 + b6 + bc + (b4 + b6 + bc) ≤ 2 ^ 70 - 2 := by decide +kernel

/-- An accepted window has a negative score. -/
theorem score_neg [Fintype V] (he : Function.Injective e) (h : HoldsN G e a) (lt : a < 2 ^ 28) (hc : check a = true) :
    side wM Ffour Fsix capW.get 16 ((host : ℤ) - 7) G (univ.image e) + side wM Ffour Fsix capW.get 16 ((host : ℤ) - 7) Gᶜ (univ.image e) < 0 := by
  rw [check, force_eq, total, force_eq] at hc
  have h' : HoldsN Gᶜ e (Nat.sub 268435455 a) := by
    refine holds_compl (by norm_num) he h lt ?_
    change a + (268435455 - a) = 268435455
    omega
  have r := (rep_one he h).add (rep_one he h')
  have t : one (Nat.sub 268435455 a) (one a 0) = one a 0 + one (Nat.sub 268435455 a) 0 := by
    rw [one_eq (Nat.sub 268435455 a) (one a 0), one_eq (Nat.sub 268435455 a) 0, zero_add]
  rw [← Nat.cast_add, ← t] at r
  exact neg_of_rep r bounds hc

/-! ## The theorem from the checks -/

open RegularCert in
theorem main_of_checks (cap : ∀ G : SimpleGraph (Fin host), ¬ HasRegGE G 7 → ∀ S, G.IsNClique 3 S → (nonNbr G S).card ≤ 16)
    (cov : ∀ G : SimpleGraph (Fin host), Cov allowMain true G 8 cls8 6118) (win : ∀ i < 6118, check (N46.entryAt cls8 i) = true)
    (G : SimpleGraph (Fin host)) : HasRegGE G 7 := by
  by_contra no
  obtain ⟨U, hU, pos⟩ := exists_both (N := host) (w := wM) (L := w0) (Fintype.card_fin _) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Ffour Fsix capW.get cap G no
  have cU := (mem_powersetCard.1 hU).2
  let e : Fin 8 → Fin host := fun i => U.orderEmbOfFin cU i
  have ran : ∀ v, (∃ x, e x = v) ↔ v ∈ U := fun v => by
    have := U.range_orderEmbOfFin cU
    rw [← mem_coe, ← this]; rfl
  have img : ∀ e' : Fin 8 → Fin host, (∀ v, (∃ x, e' x = v) ↔ ∃ x, e x = v) → univ.image e' = U := fun e' h1 => by
    ext v; rw [← ran v, ← h1 v]; simp
  rcases cov G e (U.orderEmbOfFin cU).injective with r | ⟨i, hi, e', inj, h1, lt, h2⟩ | ⟨-, i, hi, e', inj, h1, lt, h2⟩
  · exact no (bad_main r)
  · have := score_neg inj h2 lt (win i hi)
    rw [img e' h1] at this
    exact absurd pos (not_le.2 this)
  · have := score_neg inj h2 lt (win i hi)
    rw [img e' h1, compl_compl, add_comm] at this
    exact absurd pos (not_le.2 this)

end Main

end N113
