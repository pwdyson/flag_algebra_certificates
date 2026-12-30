/-
Refutations of gluing problems on `n` vertices (`n ≤ 32`): which clauses hold for a graph without the forbidden patterns and with bounded degrees, and the test of a whole case.
The variable of a pair `a < b` is `b (b-1) / 2 + a`, so its literals are `b (b-1) + 2 a` (edge) and `b (b-1) + 2 a + 1` (no edge). Core Lean only.
-/
import Rup16
namespace Rup16

/-- Literal of the pair `a < b`: `bit = 0` edge, `bit = 1` no edge. -/
def plit (a b bit : Nat) : Nat := b * (b - 1) + bit + 2 * a

/-- `i`-th entry of 5 bits. -/
noncomputable def sv (S i : Nat) : Nat := Nat.land (Nat.shiftRight S (Nat.mul (nat_lit 5) i)) (nat_lit 31)

/-- Clause: the vertices `sv S 0 < ... < sv S (m-1)` do not form the pattern `p` (bit `16 b + a` of `p`: `a < b` adjacent). -/
noncomputable def setc (S p m : Nat) : Nat :=
  Nat.rec (nat_lit 0) (fun b ih => force (sv S b) fun B => force (Nat.mul B (Nat.pred B)) fun T => force (Nat.shiftRight p (Nat.mul (nat_lit 16) b)) fun pb =>
    Nat.rec ih (fun a ih2 => Nat.lor ih2 (Nat.shiftLeft (nat_lit 1) (Nat.add (Nat.add T (Nat.land (Nat.shiftRight pb a) (nat_lit 1))) (Nat.mul (nat_lit 2) (sv S a))))) b) m

/-- Bit of the pattern. -/
def pbit (p a b : Nat) : Nat := (p >>> (16 * b)) >>> a &&& 1

theorem setc_bit (S p m : Nat) : ∀ a b, a < b → b < m → (setc S p m).testBit (plit (sv S a) (sv S b) (pbit p a b)) = true := by
  induction m with
  | zero => intro a b _ h; omega
  | succ m ih =>
    have e : setc S p (m + 1) = Nat.rec (setc S p m) (fun a ih2 => ih2 ||| 1 <<< (plit (sv S a) (sv S m) (pbit p a m))) m := by
      show force (sv S m) (fun B => force (Nat.mul B (Nat.pred B)) fun T => force (Nat.shiftRight p (Nat.mul 16 m)) fun pb =>
        Nat.rec (motive := fun _ => Nat) (setc S p m) (fun a ih2 => Nat.lor ih2 (Nat.shiftLeft 1 (Nat.add (Nat.add T (Nat.land (Nat.shiftRight pb a) 1)) (Nat.mul 2 (sv S a))))) m) = _
      simp only [force_eq]; rfl
    have inner : ∀ (z : Nat) (f : Nat → Nat) (n l : Nat), (z.testBit l = true ∨ ∃ a < n, f a = l) →
        (Nat.rec (motive := fun _ => Nat) z (fun a ih2 => ih2 ||| 1 <<< f a) n).testBit l = true := by
      intro z f n l
      induction n with
      | zero => rintro (h | ⟨a, h, _⟩); exact h; omega
      | succ n ihn =>
        intro h
        show (_ ||| 1 <<< f n).testBit l = true
        rw [Nat.testBit_or, Bool.or_eq_true]
        rcases h with h | ⟨a, h, h'⟩
        · exact Or.inl (ihn (Or.inl h))
        · by_cases ha : a = n
          · right; subst ha; rw [h', Nat.one_shiftLeft, Nat.testBit_two_pow_self]
          · exact Or.inl (ihn (Or.inr ⟨a, by omega, h'⟩))
    intro a b hab hb
    rw [e]
    apply inner _ (fun a => plit (sv S a) (sv S m) (pbit p a m))
    by_cases h : b = m
    · subst h; exact Or.inr ⟨a, hab, rfl⟩
    · exact Or.inl (ih a b hab (by omega))

/-- Clause: `v` is not adjacent to all of `sv U 0, ..., sv U (m-1)`. -/
noncomputable def degc (v U m : Nat) : Nat :=
  Nat.rec (nat_lit 0) (fun i ih => Nat.lor ih (Nat.shiftLeft (nat_lit 1) (force (sv U i) fun u =>
    Bool.rec (Nat.add (Nat.add (Nat.mul u (Nat.pred u)) (nat_lit 1)) (Nat.mul (nat_lit 2) v)) (Nat.add (Nat.add (Nat.mul v (Nat.pred v)) (nat_lit 1)) (Nat.mul (nat_lit 2) u)) (Nat.blt u v)))) m

theorem degc_bit (v U m : Nat) : ∀ i < m, (degc v U m).testBit (if sv U i < v then plit (sv U i) v 1 else plit v (sv U i) 1) = true := by
  induction m with
  | zero => intro i h; omega
  | succ m ih =>
    intro i hi
    have e : degc v U (m + 1) = degc v U m ||| 1 <<< (if sv U m < v then plit (sv U m) v 1 else plit v (sv U m) 1) := by
      show _ ||| 1 <<< (force (sv U m) _) = _
      rw [force_eq]; congr 2
      by_cases h : sv U m < v
      · rw [if_pos h, show Nat.blt (sv U m) v = true from Nat.ble_eq_true_of_le h]; rfl
      · rw [if_neg h, show Nat.blt (sv U m) v = false from by cases h' : Nat.blt (sv U m) v; rfl; exact absurd (Nat.le_of_ble_eq_true h') h]; rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : i = m
    · subst h; right; rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    · exact Or.inl (ih i (by omega))

/-- `sv S 0 < sv S 1 < ... < sv S (m-1) < n`. -/
noncomputable def incr (S n m : Nat) : Bool := Nat.rec true (fun i ih => and (Nat.blt (sv S i) (Nat.rec n (fun _ _ => sv S (Nat.succ i)) (Nat.sub m (Nat.succ i)))) ih) m

theorem incr_spec {S n m : Nat} (h : incr S n m = true) : (∀ a b, a < b → b < m → sv S a < sv S b) ∧ ∀ a < m, sv S a < n := by
  have one : ∀ j ≤ m, (Nat.rec (motive := fun _ => Bool) true (fun i ih => and (Nat.blt (sv S i) (Nat.rec n (fun _ _ => sv S (Nat.succ i)) (Nat.sub m (Nat.succ i)))) ih) j) = true →
      ∀ i < j, sv S i < (if i + 1 < m then sv S (i + 1) else n) := by
    intro j
    induction j with
    | zero => intro _ _ i h; omega
    | succ j ih =>
      intro hj h i hi
      rw [Bool.and_eq_true] at h
      by_cases hij : i = j
      · subst hij
        have h1 := Nat.le_of_ble_eq_true h.1
        by_cases h2 : i + 1 < m
        · rw [if_pos h2]
          obtain ⟨c, hc⟩ : ∃ c, Nat.sub m (Nat.succ i) = c + 1 := ⟨m - (i + 1) - 1, by show m - (i + 1) = _; omega⟩
          rw [hc] at h1; exact h1
        · rw [if_neg h2]
          have hc : Nat.sub m (Nat.succ i) = 0 := by show m - (i + 1) = 0; omega
          rw [hc] at h1; exact h1
      · exact ih (by omega) h.2 i (by omega)
  have step := one m (Nat.le_refl _) h
  have mono : ∀ a b, a < b → b < m → sv S a < sv S b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      intro hb
      have h1 := step b (by omega); rw [if_pos hb] at h1
      by_cases h2 : a = b
      · subst h2; exact h1
      · exact Nat.lt_trans (ih (by omega) (by omega)) h1
  refine ⟨mono, fun a ha => ?_⟩
  have h1 := step (m - 1) (by omega); rw [if_neg (by omega)] at h1
  by_cases h2 : a = m - 1
  · subst h2; exact h1
  · exact Nat.lt_trans (mono a (m - 1) (by omega) (by omega)) h1

/-! ### graphs -/

/-- Pattern `p` on `m` vertices occurs in the graph `adj` on `0, ..., n-1`. -/
def Occurs (adj : Nat → Nat → Bool) (n m p : Nat) : Prop :=
  ∃ s : Nat → Nat, (∀ a b, a < b → b < m → s a < s b) ∧ (∀ a < m, s a < n) ∧ ∀ a b, a < b → b < m → (adj (s a) (s b) = true ↔ pbit p a b = 1)

/-- Some vertex has `k` neighbours. -/
def Many (adj : Nat → Nat → Bool) (n k : Nat) : Prop :=
  ∃ v < n, ∃ u : Nat → Nat, (∀ a b, a < b → b < k → u a < u b) ∧ (∀ a < k, u a < n ∧ u a ≠ v ∧ adj v (u a) = true)

/-- The variables of a graph. -/
noncomputable def val (adj : Nat → Nat → Bool) (v : Nat) : Bool := by
  classical exact decide (∃ a b, a < b ∧ 2 * v = b * (b - 1) + 2 * a ∧ adj a b = true)

theorem tri_even (b : Nat) : b * (b - 1) % 2 = 0 := by
  cases b with
  | zero => rfl
  | succ b =>
    rw [Nat.succ_sub_one, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [h, Nat.mul_zero]
    · rw [show (b + 1) % 2 = 0 by omega, Nat.zero_mul]

theorem tri_mono {b c : Nat} (h : b < c) : b * (b - 1) + 2 * b ≤ c * (c - 1) := by
  have h1 : (b + 1) * b ≤ c * (c - 1) := Nat.mul_le_mul h (by omega)
  have h2 : (b + 1) * b = b * (b - 1) + 2 * b := by
    cases b with
    | zero => rfl
    | succ b => rw [Nat.succ_sub_one, Nat.mul_comm (b + 1) b, ← Nat.add_mul, Nat.mul_comm (b + 1 + 1)]
  omega

theorem pair_inj {a b c d : Nat} (h1 : a < b) (h2 : c < d) (h : b * (b - 1) + 2 * a = d * (d - 1) + 2 * c) : a = c ∧ b = d := by
  rcases Nat.lt_trichotomy b d with hb | hb | hb
  · have := tri_mono hb; omega
  · subst hb; omega
  · have := tri_mono hb; omega

theorem lit_plit (adj : Nat → Nat → Bool) {a b bit : Nat} (h : a < b) (hb : bit < 2) : lit (val adj) (plit a b bit) = (if bit = 0 then adj a b else !adj a b) := by
  have key : ∀ v, 2 * v = b * (b - 1) + 2 * a → val adj v = adj a b := by
    intro v hv
    unfold val
    cases hab : adj a b
    · simp only [decide_eq_false_iff_not]; rintro ⟨c, d, h1, h2, h3⟩
      obtain ⟨rfl, rfl⟩ := pair_inj h h1 (by omega); rw [hab] at h3; cases h3
    · simp only [decide_eq_true_eq]; exact ⟨a, b, h, hv, hab⟩
  have he := tri_even b
  unfold lit plit
  by_cases h0 : bit = 0
  · subst h0; rw [if_pos (by omega), if_pos rfl]; exact key _ (by omega)
  · obtain rfl : bit = 1 := by omega
    rw [if_neg (by omega), if_neg (by omega), key _ (by omega)]

theorem pbit_lt (p a b : Nat) : pbit p a b < 2 := by unfold pbit; rw [Nat.and_one_is_mod]; omega

theorem setc_sat {adj : Nat → Nat → Bool} {n S p m : Nat} (hi : incr S n m = true) (h : ¬ Occurs adj n m p) : Sat (val adj) (setc S p m) := by
  obtain ⟨h1, h2⟩ := incr_spec hi
  apply Classical.byContradiction; intro hno
  apply h
  refine ⟨sv S, h1, h2, fun a b hab hb => ?_⟩
  have hl : lit (val adj) (plit (sv S a) (sv S b) (pbit p a b)) = false := by
    cases h3 : lit (val adj) (plit (sv S a) (sv S b) (pbit p a b))
    · rfl
    · exact absurd ⟨_, setc_bit S p m a b hab hb, h3⟩ hno
  rw [lit_plit adj (h1 a b hab hb) (pbit_lt ..)] at hl
  have := pbit_lt p a b
  by_cases h0 : pbit p a b = 0
  · rw [if_pos h0] at hl; rw [hl, h0]; simp
  · rw [if_neg h0] at hl
    have h1' : pbit p a b = 1 := by omega
    rw [h1']; simpa using hl

theorem degc_sat {adj : Nat → Nat → Bool} (sy : ∀ a b, adj a b = adj b a) {n v U k : Nat} (hv : v < n) (hi : incr U n k = true) (hne : ∀ i < k, sv U i ≠ v)
    (h : ¬ Many adj n k) : Sat (val adj) (degc v U k) := by
  obtain ⟨h1, h2⟩ := incr_spec hi
  apply Classical.byContradiction; intro hno
  apply h
  refine ⟨v, hv, sv U, h1, fun i hik => ⟨h2 i hik, hne i hik, ?_⟩⟩
  have b := degc_bit v U k i hik
  have hl : lit (val adj) (if sv U i < v then plit (sv U i) v 1 else plit v (sv U i) 1) = false := by
    cases h3 : lit (val adj) (if sv U i < v then plit (sv U i) v 1 else plit v (sv U i) 1)
    · rfl
    · exact absurd ⟨_, b, h3⟩ hno
  have := hne i hik
  by_cases h4 : sv U i < v
  · rw [if_pos h4, lit_plit adj h4 (by omega), if_neg (by omega)] at hl; rw [sy]; simpa using hl
  · rw [if_neg h4, lit_plit adj (by omega) (by omega), if_neg (by omega)] at hl; simpa using hl

/-! ### a whole case -/

/-- `x`: number `t` of a pattern (16 bits), then the vertices. The clauses `k, k+1, ...` of `D` are such clauses, for patterns `lo ≤ t < hi` of the table `Pt` on `m` vertices. -/
noncomputable def sets (W M : Nat) (D : Tr) (Pt n m lo hi e : Nat) (l : List Nat) (k : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun k => Nat.beq k e)
    (fun x _ ih k => force (Nat.land x (nat_lit 65535)) fun t => force (Nat.shiftRight x (nat_lit 16)) fun S => and (Nat.ble lo t) (and (Nat.blt t hi) (and (incr S n m)
      (and (Nat.beq (get W M D k) (setc S (Nat.land (Nat.shiftRight Pt (Nat.mul (nat_lit 128) t)) (nat_lit 340282366920938463463374607431768211455)) m)) (force (Nat.succ k) ih))))) l k

/-- `x`: a vertex (8 bits), then `d` others. -/
noncomputable def degs (W M : Nat) (D : Tr) (n d e : Nat) (l : List Nat) (k : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun k => Nat.beq k e)
    (fun x _ ih k => force (Nat.land x (nat_lit 255)) fun v => force (Nat.shiftRight x (nat_lit 8)) fun U => and (Nat.blt v n) (and (incr U n d)
      (and (Nat.rec true (fun i ih => and (not (Nat.beq (sv U i) v)) ih) d) (and (Nat.beq (get W M D k) (degc v U d)) (force (Nat.succ k) ih))))) l k

/-- Pattern `t` of the table. -/
def pat (Pt t : Nat) : Nat := (Pt >>> (128 * t)) &&& 340282366920938463463374607431768211455

theorem sets_cons (W M : Nat) (D : Tr) (Pt n m lo hi e x : Nat) (l : List Nat) (k : Nat) : sets W M D Pt n m lo hi e (x :: l) k =
    (Nat.ble lo (x &&& 65535) && (Nat.blt (x &&& 65535) hi && (incr (x >>> 16) n m && (Nat.beq (cls W M D k) (setc (x >>> 16) (pat Pt (x &&& 65535)) m) && sets W M D Pt n m lo hi e l (k + 1))))) := by
  show force (Nat.land x 65535) (fun t => force (Nat.shiftRight x 16) fun S => and (Nat.ble lo t) (and (Nat.blt t hi) (and (incr S n m) (and (Nat.beq (get W M D k) (setc S (pat Pt t) m)) (sets W M D Pt n m lo hi e l (k + 1)))))) = _
  rw [force_eq, force_eq, get_eq]; rfl

theorem degs_cons (W M : Nat) (D : Tr) (n d e x : Nat) (l : List Nat) (k : Nat) : degs W M D n d e (x :: l) k =
    (Nat.blt (x &&& 255) n && (incr (x >>> 8) n d && (Nat.rec (motive := fun _ => Bool) true (fun i ih => and (not (Nat.beq (sv (x >>> 8) i) (x &&& 255))) ih) d &&
      (Nat.beq (cls W M D k) (degc (x &&& 255) (x >>> 8) d) && degs W M D n d e l (k + 1))))) := by
  show force (Nat.land x 255) (fun v => force (Nat.shiftRight x 8) fun U => and (Nat.blt v n) (and (incr U n d) (and (Nat.rec (motive := fun _ => Bool) true (fun i ih => and (not (Nat.beq (sv U i) v)) ih) d)
    (and (Nat.beq (get W M D k) (degc v U d)) (degs W M D n d e l (k + 1)))))) = _
  rw [force_eq, force_eq, get_eq]; rfl

theorem sets_sound {W M : Nat} {D : Tr} {Pt n m lo hi e : Nat} {adj : Nat → Nat → Bool} (h : ∀ t, lo ≤ t → t < hi → ¬ Occurs adj n m (pat Pt t)) (l : List Nat) :
    ∀ k, sets W M D Pt n m lo hi e l k = true → (∀ j < k, Sat (val adj) (cls W M D j)) → ∀ j < e, Sat (val adj) (cls W M D j) := by
  induction l with
  | nil => intro k hk hs; have : k = e := Nat.eq_of_beq_eq_true hk; subst this; exact hs
  | cons x l ih =>
    intro k hk hs
    rw [sets_cons] at hk
    simp only [Bool.and_eq_true] at hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := hk
    refine ih (k + 1) h5 fun j hj => ?_
    by_cases hjk : j = k
    · subst hjk
      have h4' : cls W M D j = setc (x >>> 16) (pat Pt (x &&& 65535)) m := Nat.eq_of_beq_eq_true h4
      rw [h4']; exact setc_sat h3 (h _ (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2))
    · exact hs j (by omega)

theorem degs_sound {W M : Nat} {D : Tr} {n d e : Nat} {adj : Nat → Nat → Bool} (sy : ∀ a b, adj a b = adj b a) (h : ¬ Many adj n d) (l : List Nat) :
    ∀ k, degs W M D n d e l k = true → (∀ j < k, Sat (val adj) (cls W M D j)) → ∀ j < e, Sat (val adj) (cls W M D j) := by
  induction l with
  | nil => intro k hk hs; have : k = e := Nat.eq_of_beq_eq_true hk; subst this; exact hs
  | cons x l ih =>
    intro k hk hs
    rw [degs_cons] at hk
    simp only [Bool.and_eq_true] at hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := hk
    refine ih (k + 1) h5 fun j hj => ?_
    by_cases hjk : j = k
    · subst hjk
      have h4' : cls W M D j = degc (x &&& 255) (x >>> 8) d := Nat.eq_of_beq_eq_true h4
      rw [h4']
      refine degc_sat sy (Nat.le_of_ble_eq_true h1) h2 ?_ h
      have : ∀ d, (Nat.rec (motive := fun _ => Bool) true (fun i ih => and (not (Nat.beq (sv (x >>> 8) i) (x &&& 255))) ih) d) = true → ∀ i < d, sv (x >>> 8) i ≠ x &&& 255 := by
        intro d
        induction d with
        | zero => intro _ i hi; omega
        | succ d ihd =>
          intro hd i hi he
          rw [Bool.and_eq_true] at hd
          by_cases hid : i = d
          · subst hid; rw [he] at hd; simp at hd
          · exact ihd hd.2 i (by omega) he
      exact this d h3
    · exact hs j (by omega)

/-- The literals that the known pairs make false: `Ke`, `Kn` list the known edges and non-edges as numbers `32 b + a`. -/
noncomputable def known (bit : Nat) (l : List Nat) (z : Nat) : Nat :=
  List.rec z (fun x _ ih => force (Nat.shiftRight x (nat_lit 5)) fun b => Nat.lor ih (Nat.shiftLeft (nat_lit 1) (Nat.add (Nat.add (Nat.mul b (Nat.pred b)) bit) (Nat.mul (nat_lit 2) (Nat.land x (nat_lit 31)))))) l

theorem known_spec (bit : Nat) (l : List Nat) (z i : Nat) (h : (known bit l z).testBit i = true) : z.testBit i = true ∨ ∃ x ∈ l, i = plit (x &&& 31) (x >>> 5) bit := by
  induction l with
  | nil => exact Or.inl h
  | cons x l ih =>
    have e : known bit (x :: l) z = known bit l z ||| 1 <<< plit (x &&& 31) (x >>> 5) bit := by
      show force (Nat.shiftRight x 5) (fun b => Nat.lor (known bit l z) (Nat.shiftLeft 1 (Nat.add (Nat.add (Nat.mul b (Nat.pred b)) bit) (Nat.mul 2 (Nat.land x 31))))) = _; rw [force_eq]; rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rcases ih h with h | ⟨y, hy, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
      exact Or.inr ⟨x, List.mem_cons_self .., (of_decide_eq_true h).symm⟩

/-- All pairs `32 b + a` of the list have `a < b`. -/
noncomputable def pairs (l : List Nat) : Bool := List.rec true (fun x _ ih => and (Nat.blt (Nat.land x (nat_lit 31)) (Nat.shiftRight x (nat_lit 5))) ih) l

theorem pairs_spec {l : List Nat} (h : pairs l = true) : ∀ x ∈ l, x &&& 31 < x >>> 5 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y l ih =>
    have h' : (Nat.blt (y &&& 31) (y >>> 5) && pairs l) = true := h
    rw [Bool.and_eq_true] at h'
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_of_ble_eq_true h'.1
    · exact ih h'.2 x hx

/-! ### regular sets of any size -/

/-- Degree of `v` in the pattern `p` on `m` vertices. -/
noncomputable def rdeg (p v m : Nat) : Nat := Nat.rec (nat_lit 0) (fun u ih => Nat.add ih (Bool.rec (Bool.rec (nat_lit 0) (pbit p v u) (Nat.blt v u)) (pbit p u v) (Nat.blt u v))) m

noncomputable def isReg (p m : Nat) : Bool := Nat.rec true (fun v ih => and (Nat.beq (rdeg p v m) (rdeg p (nat_lit 0) m)) ih) m

theorem isReg_spec {p m : Nat} (h : isReg p m = true) : ∀ v < m, rdeg p v m = rdeg p 0 m := by
  have : ∀ j, (Nat.rec (motive := fun _ => Bool) true (fun v ih => and (Nat.beq (rdeg p v m) (rdeg p 0 m)) ih) j) = true → ∀ v < j, rdeg p v m = rdeg p 0 m := by
    intro j
    induction j with
    | zero => intro _ v hv; omega
    | succ j ih =>
      intro h v hv
      rw [Bool.and_eq_true] at h
      by_cases e : v = j
      · subst e; exact Nat.eq_of_beq_eq_true h.1
      · exact ih h.2 v (by omega)
  exact this m h

/-- `x`: the number `m` of vertices (8 bits), the vertices (80 bits), the pattern, which must be regular. -/
noncomputable def bigs (W M : Nat) (D : Tr) (n e : Nat) (l : List Nat) (k : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun k => Nat.beq k e)
    (fun x _ ih k => force (Nat.land x (nat_lit 255)) fun m => force (Nat.land (Nat.shiftRight x (nat_lit 8)) (nat_lit 1208925819614629174706175)) fun S => force (Nat.shiftRight x (nat_lit 88)) fun p =>
      and (Nat.ble (nat_lit 6) m) (and (isReg p m) (and (incr S n m) (and (Nat.beq (get W M D k) (setc S p m)) (force (Nat.succ k) ih))))) l k

theorem bigs_sound {W M : Nat} {D : Tr} {n e : Nat} {adj : Nat → Nat → Bool} (h : ∀ m p, 6 ≤ m → isReg p m = true → ¬ Occurs adj n m p) (l : List Nat) :
    ∀ k, bigs W M D n e l k = true → (∀ j < k, Sat (val adj) (cls W M D j)) → ∀ j < e, Sat (val adj) (cls W M D j) := by
  induction l with
  | nil => intro k hk hs; have : k = e := Nat.eq_of_beq_eq_true hk; subst this; exact hs
  | cons x l ih =>
    intro k hk hs
    have hk' : force (Nat.land x 255) (fun m => force (Nat.land (Nat.shiftRight x 8) 1208925819614629174706175) fun S => force (Nat.shiftRight x 88) fun p =>
      and (Nat.ble 6 m) (and (isReg p m) (and (incr S n m) (and (Nat.beq (get W M D k) (setc S p m)) (force (Nat.succ k) fun k => bigs W M D n e l k))))) = true := hk
    simp only [force_eq, get_eq, Bool.and_eq_true] at hk'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hk'
    refine ih (k + 1) h5 fun j hj => ?_
    by_cases hjk : j = k
    · subst hjk
      rw [Nat.eq_of_beq_eq_true h4]; exact setc_sat h3 (h _ _ (Nat.le_of_ble_eq_true h1) h2)
    · exact hs j (by omega)

/-- What the graphs in question avoid: regular sets of six or more vertices, four mutually adjacent (`K` is that pattern), five independent, a vertex with `d` neighbours. -/
structure Avoid (K n d : Nat) (adj : Nat → Nat → Bool) : Prop where
  sy : ∀ a b, adj a b = adj b a
  reg : ∀ m p, 6 ≤ m → isReg p m = true → ¬ Occurs adj n m p
  four : ¬ Occurs adj n 4 K
  five : ¬ Occurs adj n 5 0
  deg : ¬ Many adj n d

/-- No such graph on `n` vertices has the edges `es` and the non-edges `ns` (numbers `32 b + a`). -/
def Refuted (K n d : Nat) (es ns : List Nat) : Prop :=
  ∀ adj : Nat → Nat → Bool, Avoid K n d adj → (∀ x ∈ es, adj (x &&& 31) (x >>> 5) = true) → (∀ x ∈ ns, adj (x &&& 31) (x >>> 5) = false) → False

/-- For the graphs in question: if the clauses before `i` are true, so are those before `e`. -/
def Step (W M : Nat) (D : Tr) (K n d X i e : Nat) : Prop :=
  ∀ adj : Nat → Nat → Bool, Avoid K n d adj → (∀ l, X.testBit l = true → lit (val adj) l = false) → (∀ j < i, Sat (val adj) (cls W M D j)) → ∀ j < e, Sat (val adj) (cls W M D j)

theorem Step.trans {W M : Nat} {D : Tr} {K n d X i j e : Nat} (h1 : Step W M D K n d X i j) (h2 : Step W M D K n d X j e) : Step W M D K n d X i e :=
  fun adj a f g => h2 adj a f (h1 adj a f g)

/-- Patterns `lo ≤ t < hi` of the table are regular. -/
theorem stepr {W M : Nat} {D : Tr} {Pt K n d X i e m lo hi : Nat} (h6 : 6 ≤ m) (ok : ∀ t, lo ≤ t → t < hi → isReg (pat Pt t) m = true) (l : List Nat)
    (h : sets W M D Pt n m lo hi e l i = true) : Step W M D K n d X i e :=
  fun _ a _ hs => sets_sound (fun t h1 h2 => a.reg m _ h6 (ok t h1 h2)) l i h hs
theorem step4 {W M : Nat} {D : Tr} {Pt K n d X i e t : Nat} (ok : pat Pt t = K) (l : List Nat) (h : sets W M D Pt n 4 t (t + 1) e l i = true) : Step W M D K n d X i e :=
  fun _ a _ hs => sets_sound (fun s h1 h2 => by have : s = t := (by omega); subst this; rw [ok]; exact a.four) l i h hs
theorem step5 {W M : Nat} {D : Tr} {Pt K n d X i e t : Nat} (ok : pat Pt t = 0) (l : List Nat) (h : sets W M D Pt n 5 t (t + 1) e l i = true) : Step W M D K n d X i e :=
  fun _ a _ hs => sets_sound (fun s h1 h2 => by have : s = t := (by omega); subst this; rw [ok]; exact a.five) l i h hs
theorem stepb {W M : Nat} {D : Tr} {K n d X i e : Nat} (l : List Nat) (h : bigs W M D n e l i = true) : Step W M D K n d X i e :=
  fun _ a _ hs => bigs_sound a.reg l i h hs
theorem stepd {W M : Nat} {D : Tr} {K n d X i e : Nat} (l : List Nat) (h : degs W M D n d e l i = true) : Step W M D K n d X i e :=
  fun _ a _ hs => degs_sound a.sy a.deg l i h hs
theorem stepl {W L M R E q Q Rq : Nat} {D : Tr} {K n d X i e : Nat} (g : Good W L M R E q Q Rq) (hX : Nat.blt X (Nat.shiftLeft 1 L) = true) (l : List Nat)
    (h : all W M R E q Q Rq D X e l i = true) : Step W M D K n d X i e :=
  fun _ _ hf hs => all_sound g (by have := Nat.le_of_ble_eq_true hX; rw [← Nat.one_shiftLeft]; exact this) _ hf l i h hs

/-- `X` is the literals made false by the known pairs, and clause `e - 1` is empty. -/
noncomputable def ends (W M : Nat) (D : Tr) (X e : Nat) (es ns : List Nat) : Bool :=
  and (pairs es) <| and (pairs ns) <| and (Nat.beq X (known (nat_lit 1) es (known (nat_lit 0) ns (nat_lit 0)))) <|
  and (Nat.blt (nat_lit 0) e) (Nat.beq (get W M D (Nat.pred e)) (nat_lit 0))

theorem refuted {W M : Nat} {D : Tr} {K n d X e : Nat} {es ns : List Nat} (h : ends W M D X e es ns = true) (s : Step W M D K n d X 0 e) : Refuted K n d es ns := by
  intro adj av he hn
  unfold ends at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨p1, p2, hX, h0, hl⟩ := h
  have hX' := Nat.eq_of_beq_eq_true hX
  have a5 := s adj av (fun l hl => by
    rw [hX'] at hl
    rcases known_spec _ _ _ _ hl with hl | ⟨x, hx, rfl⟩
    · rcases known_spec _ _ _ _ hl with hl | ⟨x, hx, rfl⟩
      · rw [Nat.zero_testBit] at hl; cases hl
      · rw [lit_plit adj (pairs_spec p2 x hx) (by omega), if_pos rfl]; exact hn x hx
    · rw [lit_plit adj (pairs_spec p1 x hx) (by omega), if_neg (by omega), he x hx]; rfl) (fun j hj => absurd hj (Nat.not_lt_zero j))
  have h0' : 0 < e := Nat.le_of_ble_eq_true h0
  obtain ⟨l, hl', _⟩ := a5 (e - 1) (by omega)
  rw [show cls W M D (e - 1) = 0 from (get_eq ..).symm.trans (Nat.eq_of_beq_eq_true hl), Nat.zero_testBit] at hl'
  cases hl'

end Rup16
#print axioms Rup16.refuted
#print axioms Rup16.stepl
