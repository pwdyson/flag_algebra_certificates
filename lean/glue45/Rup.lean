/-
A checker for refutations with hints that Lean's kernel runs fast: one lemma is one test on packed numbers.
A clause is a mask of literals, literal `2 v` / `2 v + 1` = variable `v` true / false, in a slot of `W` bits whose top bit is free.
`D` holds the clauses, slot after slot: first the given ones, then the lemmas. A lemma comes with the slots (hints) of the clauses that refute its negation, `q` bits each.
Core Lean only.
-/
namespace Rup

/-! ### packed numbers -/

/-- `f 0, ..., f (m-1)` in slots of `W` bits. -/
def pack (W : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => pack W f m + f m * 2 ^ (W * m)

theorem pack_lt {W f} (m : Nat) (h : ∀ k < m, f k < 2 ^ W) : pack W f m < 2 ^ (W * m) := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have h1 := ih fun k hk => h k (by omega)
    have h2 := h m (by omega)
    have h3 : (f m + 1) * 2 ^ (W * m) ≤ 2 ^ W * 2 ^ (W * m) := Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ (W * (m + 1)) = 2 ^ W * 2 ^ (W * m) := by rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [h4]; simp only [pack]; rw [Nat.add_mul] at h3; omega

theorem testBit_pack {W f} (m : Nat) (h : ∀ k < m, f k < 2 ^ W) {k j : Nat} (hk : k < m) (hj : j < W) :
    (pack W f m).testBit (W * k + j) = (f k).testBit j := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h1 := pack_lt m fun k hk => h k (by omega)
    have e : pack W f (m + 1) = 2 ^ (W * m) * f m + pack W f m := by simp only [pack]; rw [Nat.mul_comm (f m)]; omega
    rw [e, Nat.testBit_two_pow_mul_add _ h1]
    by_cases hkm : k = m
    · subst hkm; simp; intro; omega
    · have : W * k + W ≤ W * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      rw [if_pos (by omega)]; exact ih (fun k hk => h k (by omega)) (by omega)

theorem pack_add (W f g) (m : Nat) : pack W f m + pack W g m = pack W (fun k => f k + g k) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pack]; rw [← ih, Nat.add_mul]; omega

theorem pack_mul (W f c) (m : Nat) : pack W f m * c = pack W (fun k => f k * c) m := by
  induction m with
  | zero => simp [pack]
  | succ m ih => simp only [pack]; rw [← ih, Nat.add_mul, Nat.mul_right_comm]

theorem pack_congr {W f g} (m : Nat) (h : ∀ k < m, f k = g k) : pack W f m = pack W g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pack]; rw [ih fun k hk => h k (by omega), h m (by omega)]

/-- Every number below `2 ^ (W m)` is packed. -/
theorem eq_pack (W : Nat) (m X : Nat) (h : X < 2 ^ (W * m)) : X = pack W (fun k => X / 2 ^ (W * k) % 2 ^ W) m := by
  induction m generalizing X with
  | zero => simp [pack] at h ⊢; exact h
  | succ m ih =>
    have h1 := ih (X % 2 ^ (W * m)) (Nat.mod_lt _ (Nat.two_pow_pos _))
    have h2 : X / 2 ^ (W * m) < 2 ^ W := by
      apply Nat.div_lt_of_lt_mul; rwa [← Nat.pow_add, ← Nat.mul_succ]
    simp only [pack]
    rw [Nat.mod_eq_of_lt h2]
    have h3 : pack W (fun k => X % 2 ^ (W * m) / 2 ^ (W * k) % 2 ^ W) m = pack W (fun k => X / 2 ^ (W * k) % 2 ^ W) m := by
      apply pack_congr; intro k hk
      have hle : W * k + W ≤ W * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases hj : j < W
      · simp [hj]; intro; omega
      · simp [hj]
    rw [← h3, ← h1]
    have := Nat.div_add_mod X (2 ^ (W * m)); rw [Nat.mul_comm] at this; omega

/-! ### the checker -/

noncomputable def force {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (f (nat_lit 0)) (fun m _ => f (Nat.succ m)) n
@[simp] theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

/-- The clauses of the `m` hints in `H`, slot by slot; `Q = 2 ^ q - 1`, `M = 2 ^ (W-1) - 1`. -/
noncomputable def gather (W M q Q D H m : Nat) : Nat :=
  Nat.rec (nat_lit 0) (fun k ih => force (Nat.land (Nat.shiftRight H (Nat.mul q k)) Q) fun j => force (Nat.shiftRight j (nat_lit 6)) fun b => Nat.add ih (Nat.shiftLeft
    (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight D (Nat.mul (Nat.mul W (nat_lit 64)) b)) (Nat.pred (Nat.shiftLeft (nat_lit 1) (Nat.mul W (nat_lit 64))))) (Nat.mul W (Nat.land j (nat_lit 63)))) M) (Nat.mul W k))) m

noncomputable def sm (s X : Nat) : Nat := force X fun X => Nat.lor X (Nat.shiftLeft X s)

/-- `2 ^ t` slots: each slot becomes the union of the slots up to it. -/
noncomputable def pre (W X t : Nat) : Nat := Nat.rec X (fun k ih => sm (Nat.shiftLeft W k) ih) t

/-- `R`, `Rq`: 1 in each of 128 slots of `W`, `q` bits; `E`: 1 at each even place below `W - 1`, in 128 slots. -/
noncomputable def chk (W M R E q Q Rq D F i m t H T : Nat) : Bool :=
  and (Nat.ble m (nat_lit 128)) <| and (Nat.beq (Nat.shiftRight H (Nat.mul q m)) (nat_lit 0)) <|
  force (Nat.shiftRight Rq (Nat.mul q (Nat.sub (nat_lit 128) m))) fun rq =>
  force (Nat.shiftLeft (nat_lit 1) (Nat.pred q)) fun K =>
  and (Nat.beq (Nat.land H (Nat.mul rq K)) (nat_lit 0)) <|
  and (Nat.beq (Nat.land (Nat.add H (Nat.mul rq (Nat.sub K i))) (Nat.mul rq K)) (nat_lit 0)) <|
  force (gather W M q Q D H m) fun C => force (Nat.shiftRight R (Nat.mul W (Nat.sub (nat_lit 128) m))) fun r =>
  force (Nat.land C (Nat.mul r T)) fun CT => force (Nat.xor C CT) fun P =>
  and (Nat.beq (Nat.shiftRight P (Nat.mul W (Nat.pred m))) (nat_lit 0)) <|
  and (Nat.beq (Nat.land P (Nat.add P (Nat.mul r M))) (nat_lit 0)) <|
  force (Nat.lor (Nat.shiftLeft (Nat.land P E) (nat_lit 1)) (Nat.land (Nat.shiftRight P (nat_lit 1)) E)) fun N =>
  Nat.beq (Nat.land CT (Nat.lor (Nat.mul r F) (Nat.shiftLeft (pre W N t) W))) CT

/-- One lemma, packed: `m` (8 bits), `t` with `m ≤ 2 ^ t` (8 bits), `T` (`W` bits), hints `H`. -/
noncomputable def one (W M R E q Q Rq D X i x : Nat) : Bool :=
  force (Nat.land x (nat_lit 255)) fun m => force (Nat.shiftRight x (nat_lit 16)) fun y => force (Nat.shiftRight y W) fun H =>
  and (Nat.blt (nat_lit 0) m) (chk W M R E q Q Rq D (Nat.lor X (Nat.land (Nat.shiftRight D (Nat.mul W i)) M)) i m (Nat.land (Nat.shiftRight x (nat_lit 8)) (nat_lit 255)) H (Nat.land y M))

/-- Lemmas `i, i+1, ...` up to `e`. `X`: literals known to be false throughout. -/
noncomputable def all (W M R E q Q Rq D X e : Nat) (l : List Nat) (i : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun i => Nat.beq i e) (fun x _ ih i => and (one W M R E q Q Rq D X i x) (force (Nat.succ i) ih)) l i

/-! ### the proof -/

/-- Literal `l` is true. -/
def lit (σ : Nat → Bool) (l : Nat) : Bool := if l % 2 = 0 then σ (l / 2) else !σ (l / 2)

/-- Some literal of the clause is true. -/
def Sat (σ : Nat → Bool) (c : Nat) : Prop := ∃ l, c.testBit l = true ∧ lit σ l = true

/-- Clause `k` of `D`. -/
def cls (W M D k : Nat) : Nat := (D >>> (W * k)) &&& M

theorem le_one_bit (x : Nat) : x &&& (x - 1) = 0 → ∀ a b, x.testBit a = true → x.testBit b = true → a = b := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro h a b ha hb
    by_cases h0 : x = 0
    · subst h0; simp at ha
    have bits : ∀ j, ¬ (x.testBit j = true ∧ (x - 1).testBit j = true) := fun j hj => by
      have := congrArg (·.testBit j) h; simp [hj.1, hj.2] at this
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · have hy : (x / 2) &&& (x / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        have := bits (j + 1)
        rw [Nat.testBit_succ, Nat.testBit_succ, show (x - 1) / 2 = x / 2 - 1 by omega] at this
        simp only [Nat.testBit_and, Nat.zero_testBit]
        cases h3 : (x / 2).testBit j <;> cases h4 : (x / 2 - 1).testBit j <;> simp_all
      have z : x.testBit 0 = false := by simp [Nat.testBit_zero, h2]
      cases a with
      | zero => simp [z] at ha
      | succ a => cases b with
        | zero => simp [z] at hb
        | succ b => rw [Nat.testBit_succ] at ha hb; rw [ih (x / 2) (by omega) hy a b ha hb]
    · have only0 : ∀ j, x.testBit j = true → j = 0 := by
        intro j hj
        cases j with
        | zero => rfl
        | succ j => exact absurd ⟨hj, by rw [Nat.testBit_succ] at hj ⊢; rwa [show (x - 1) / 2 = x / 2 by omega]⟩ (bits (j + 1))
      rw [only0 a ha, only0 b hb]

theorem one_bit_slot {K x : Nat} (hx : x < 2 ^ K) (h : ∀ j, j < K → ¬ (x.testBit j = true ∧ (x + (2 ^ K - 1)).testBit j = true)) :
    ∀ a b, x.testBit a = true → x.testBit b = true → a = b := by
  by_cases h0 : x = 0
  · subst h0; intro a b ha; simp at ha
  apply le_one_bit
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hj : j < K
  · have := h j hj
    have hp := Nat.two_pow_pos K
    rw [show x + (2 ^ K - 1) = 2 ^ K * 1 + (x - 1) by omega, Nat.testBit_two_pow_mul_add _ (by omega : x - 1 < 2 ^ K), if_pos hj] at this
    cases h3 : x.testBit j <;> cases h4 : (x - 1).testBit j <;> simp_all
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl

theorem rep_shift (W n m : Nat) (h : m ≤ n) (hW : 0 < W) : pack W (fun _ => 1) n >>> (W * (n - m)) = pack W (fun _ => 1) m := by
  have h1 : ∀ k < n, (fun _ : Nat => 1) k < 2 ^ W := fun _ _ => Nat.one_lt_two_pow (by omega)
  have split : ∀ a b, pack W (fun _ => 1) (a + b) = pack W (fun _ => 1) a + pack W (fun _ => 1) b * 2 ^ (W * a) := by
    intro a b
    induction b with
    | zero => simp [pack]
    | succ b ih => rw [← Nat.add_assoc]; simp only [pack]; rw [ih, Nat.add_mul, Nat.mul_add, Nat.pow_add]; simp only [Nat.one_mul]; rw [Nat.mul_comm (2 ^ (W * a))]; omega
  have h2 := split (n - m) m
  rw [show n - m + m = n by omega] at h2
  rw [h2, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (pack_lt _ fun k _ => h1 k (by omega)), Nat.zero_add]

theorem cls_block (W K D j : Nat) (hK : K ≤ W) : ((D >>> (W * 64 * (j >>> 6)) &&& (1 <<< (W * 64) - 1)) >>> (W * (j &&& 63))) &&& (2 ^ K - 1) = cls W (2 ^ K - 1) D j := by
  have h1 : j >>> 6 = j / 64 := Nat.shiftRight_eq_div_pow j 6
  have h2 : j &&& 63 = j % 64 := Nat.and_two_pow_sub_one_eq_mod j 6
  have h3 : W * 64 * (j / 64) + W * (j % 64) = W * j := by rw [Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod]
  have h4 : W * (j % 64) + W ≤ W * 64 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (by omega))
  rw [h1, h2, Nat.one_shiftLeft]; unfold cls
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · rw [show W * 64 * (j / 64) + (W * (j % 64) + i) = W * j + i by omega, decide_eq_true (show W * (j % 64) + i < W * 64 by omega), Bool.and_true]
  · simp [hi]

theorem gather_eq (W K q D H m : Nat) (hK : K ≤ W) : gather W (2 ^ K - 1) q (2 ^ q - 1) D H m = pack W (fun k => cls W (2 ^ K - 1) D (H / 2 ^ (q * k) % 2 ^ q)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (force (Nat.land (Nat.shiftRight H (Nat.mul q m)) (2 ^ q - 1)) fun j => force (Nat.shiftRight j 6) fun b => Nat.add (gather W (2 ^ K - 1) q (2 ^ q - 1) D H m) (Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.land
      (Nat.shiftRight D (Nat.mul (Nat.mul W 64) b)) (Nat.pred (Nat.shiftLeft 1 (Nat.mul W 64)))) (Nat.mul W (Nat.land j 63))) (2 ^ K - 1)) (Nat.mul W m))) = _
    rw [force_eq, force_eq, ih]; simp only [pack]
    show _ + (((D >>> (W * 64 * (((H >>> (q * m)) &&& (2 ^ q - 1)) >>> 6)) &&& (1 <<< (W * 64) - 1)) >>> (W * (((H >>> (q * m)) &&& (2 ^ q - 1)) &&& 63))) &&& (2 ^ K - 1)) <<< (W * m) = _
    rw [cls_block W K D _ hK, Nat.and_two_pow_sub_one_eq_mod _ q, Nat.shiftRight_eq_div_pow H, Nat.shiftLeft_eq]

theorem pre_bit (W N t : Nat) : ∀ k j, j < W → (pre W N t).testBit (W * k + j) = true → ∃ k', k' ≤ k ∧ N.testBit (W * k' + j) = true := by
  induction t with
  | zero => intro k j _ h; exact ⟨k, Nat.le_refl _, h⟩
  | succ t ih =>
    intro k j hj h
    have e : pre W N (t + 1) = pre W N t ||| (pre W N t) <<< (W <<< t) := by
      show sm (W <<< t) (pre W N t) = _; simp only [sm, force_eq]; rfl
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq] at h
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact ih k j hj h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : 2 ^ t ≤ k := by
        rcases Nat.lt_or_ge k (2 ^ t) with h2 | h2
        · have : W * k + W ≤ W * 2 ^ t := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
          omega
        · exact h2
      have h3 : W * k + j - W * 2 ^ t = W * (k - 2 ^ t) + j := by
        rw [Nat.mul_sub]; have := Nat.mul_le_mul_left W h1; omega
      rw [h3] at h
      obtain ⟨k', hk', hb⟩ := ih _ j hj h.2
      exact ⟨k', Nat.le_trans hk' (Nat.sub_le _ _), hb⟩

theorem lit_neg (σ : Nat → Bool) (l l' : Nat) (h : (l % 2 = 0 ∧ l' = l + 1) ∨ (l' % 2 = 0 ∧ l = l' + 1)) (ht : lit σ l = true) : lit σ l' = false := by
  unfold lit at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h2; rw [if_pos h1] at ht; rw [if_neg (by omega), show (l + 1) / 2 = l / 2 by omega, ht]; rfl
  · subst h2; rw [if_neg (by omega), show (l' + 1) / 2 = l' / 2 by omega] at ht; rw [if_pos h1]; simpa using ht

/-- What the constants of a run must be; checked once by the kernel. `W = K + 1`. -/
structure Good (W K M R E q Q Rq : Nat) : Prop where
  hW : W = K + 1
  hM : M = 2 ^ K - 1
  hR : R = pack W (fun _ => 1) 128
  hE : ∀ k j, j < W → E.testBit (W * k + j) = true → j % 2 = 0 ∧ j + 1 < W
  hq : 0 < q
  hQ : Q = 2 ^ q - 1
  hRq : Rq = pack q (fun _ => 1) 128

theorem chk_sound {W K M R E q Q Rq D F i m t H T : Nat} (g : Good W K M R E q Q Rq) (hF : F < 2 ^ W) (hm : 0 < m)
    (h : chk W M R E q Q Rq D F i m t H T = true) (σ : Nat → Bool) (hs : ∀ k < i, Sat σ (cls W M D k)) : ∃ l, F.testBit l = true ∧ lit σ l = true := by
  obtain ⟨hW, hM, hR, hE, hq, hQ, hRq⟩ := g
  have hKW : 2 ^ K < 2 ^ W := Nat.pow_lt_pow_right (by omega) (by omega)
  subst hM hR hQ hRq
  simp only [chk, force_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hm8 : m ≤ 128 := Nat.le_of_ble_eq_true h1
  have e1 : (pack q (fun _ => 1) 128).shiftRight (q.mul (Nat.sub 128 m)) = pack q (fun _ => 1) m := rep_shift q 128 m hm8 hq
  have e2 : (pack W (fun _ => 1) 128).shiftRight (W.mul (Nat.sub 128 m)) = pack W (fun _ => 1) m := rep_shift W 128 m hm8 (by omega)
  rw [e1] at h3 h4
  rw [gather_eq _ _ _ _ _ _ (by omega), e2] at h5 h6 h7
  have h2 : H >>> (q * m) = 0 := Nat.eq_of_beq_eq_true h2
  have h3 : H &&& (pack q (fun _ => 1) m * (1 <<< (q - 1))) = 0 := Nat.eq_of_beq_eq_true h3
  have h4 : (H + pack q (fun _ => 1) m * (1 <<< (q - 1) - i)) &&& (pack q (fun _ => 1) m * (1 <<< (q - 1))) = 0 := Nat.eq_of_beq_eq_true h4
  -- the hints are slots before `i`
  have hH : H < 2 ^ (q * m) := by
    rw [Nat.shiftRight_eq_div_pow] at h2
    rcases Nat.lt_or_ge H (2 ^ (q * m)) with h | h
    · exact h
    · have := Nat.div_pos h (Nat.two_pow_pos _); omega
  have hidx : ∀ k < m, H / 2 ^ (q * k) % 2 ^ q < i := by
    intro k hk
    have hp : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have hpos := Nat.two_pow_pos (q - 1)
    have eH := eq_pack q m H hH
    rw [Nat.one_shiftLeft, pack_mul] at h3 h4
    rw [pack_mul] at h4
    generalize hh : (fun k => H / 2 ^ (q * k) % 2 ^ q) = f at eH
    have hf : ∀ k, f k < 2 ^ q := fun k => by rw [← hh]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have b3 := congrArg (·.testBit (q * k + (q - 1))) h3
    have b4 := congrArg (·.testBit (q * k + (q - 1))) h4
    simp only [Nat.testBit_and, Nat.zero_testBit] at b3 b4
    have t1 : (pack q (fun _ => 1 * 2 ^ (q - 1)) m).testBit (q * k + (q - 1)) = true := by
      rw [testBit_pack m (fun _ _ => by show 1 * 2 ^ (q - 1) < 2 ^ q; omega) hk (by omega)]; simp
    rw [t1, Bool.and_true] at b3 b4
    rw [eH, testBit_pack m (fun k _ => hf k) hk (by omega)] at b3
    have top : ∀ k < m, f k < 2 ^ (q - 1) := by
      intro k hk
      have b := congrArg (·.testBit (q * k + (q - 1))) h3
      simp only [Nat.testBit_and, Nat.zero_testBit] at b
      rw [testBit_pack (f := fun _ => 1 * 2 ^ (q - 1)) m (fun _ _ => by show 1 * 2 ^ (q - 1) < 2 ^ q; omega) hk (by omega), eH, testBit_pack m (fun k _ => hf k) hk (by omega)] at b
      simp at b
      have := hf k
      rw [Nat.testBit_eq_decide_div_mod_eq] at b
      simp at b
      have h5 : f k / 2 ^ (q - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
      rcases Nat.lt_or_ge (f k) (2 ^ (q - 1)) with h | h
      · exact h
      · have := Nat.div_pos h hpos; omega
    rw [eH, pack_add, testBit_pack m (fun k hk => by have := top k hk; omega) hk (by omega)] at b4
    have hfk := top k hk
    show (fun k => H / 2 ^ (q * k) % 2 ^ q) k < i
    rw [hh]
    rw [Nat.testBit_eq_decide_div_mod_eq] at b4
    simp only [decide_eq_false_iff_not] at b4
    rcases Nat.lt_or_ge (f k) i with h | h
    · exact h
    · exfalso; apply b4
      have h6 : f k + 1 * (2 ^ (q - 1) - i) = 2 ^ (q - 1) * 1 + (f k - i) := by omega
      rw [h6, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega)]
  -- the slots
  generalize hc : (fun k => cls W (2 ^ K - 1) D (H / 2 ^ (q * k) % 2 ^ q)) = c at h5 h6 h7
  have hcs : ∀ k < m, Sat σ (c k) := fun k hk => by rw [← hc]; exact hs _ (hidx k hk)
  have hcK : ∀ k, c k < 2 ^ K := fun k => by
    rw [← hc]; show _ &&& _ < _; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hcW : ∀ k < m, c k < 2 ^ W := fun k _ => Nat.lt_trans (hcK k) hKW
  generalize hC : pack W c m = C at h5 h6 h7
  have hCb : ∀ k < m, ∀ j, j < W → C.testBit (W * k + j) = (c k).testBit j := fun k hk j hj => by rw [← hC]; exact testBit_pack m hcW hk hj
  generalize hCT : C.land ((pack W (fun _ => 1) m).mul T) = CT at h5 h6 h7
  have hCTb : ∀ b, CT.testBit b = true → C.testBit b = true := fun b hb => by
    rw [← hCT] at hb; have : (C &&& (pack W (fun _ => 1) m).mul T).testBit b = true := hb
    rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.1
  generalize hP : C.xor CT = P at h5 h6 h7
  have hPb : ∀ b, P.testBit b = (C.testBit b ^^ CT.testBit b) := fun b => by rw [← hP]; exact Nat.testBit_xor ..
  have h5 : P >>> (W * (m - 1)) = 0 := Nat.eq_of_beq_eq_true h5
  have h6 : P &&& (P + pack W (fun _ => 1) m * (2 ^ K - 1)) = 0 := Nat.eq_of_beq_eq_true h6
  have h7 : CT &&& (pack W (fun _ => 1) m * F ||| (pre W (((P &&& E) <<< 1) ||| ((P >>> 1) &&& E)) t) <<< W) = CT := Nat.eq_of_beq_eq_true h7
  have hPlt : P < 2 ^ (W * m) := by
    rw [← hP]; have hC' : C < 2 ^ (W * m) := by rw [← hC]; exact pack_lt m hcW
    exact Nat.xor_lt_two_pow hC' (Nat.lt_of_le_of_lt (by rw [← hCT]; exact Nat.and_le_left) hC')
  have ePk := eq_pack W m P hPlt
  generalize hp : (fun k => P / 2 ^ (W * k) % 2 ^ W) = p at ePk
  have hpW : ∀ k < m, p k < 2 ^ W := fun k _ => by rw [← hp]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpb : ∀ k < m, ∀ j, j < W → P.testBit (W * k + j) = (p k).testBit j := fun k hk j hj => by rw [ePk]; exact testBit_pack m hpW hk hj
  have hpc : ∀ k < m, ∀ j, (p k).testBit j = true → (c k).testBit j = true := by
    intro k hk j hj
    have hjW : j < W := by
      rcases Nat.lt_or_ge j W with h | h
      · exact h
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hpW k hk) (Nat.pow_le_pow_right (by omega) h))] at hj; cases hj
    rw [← hpb k hk j hjW, hPb] at hj
    rw [← hCb k hk j hjW]
    cases h8 : C.testBit (W * k + j)
    · cases h9 : CT.testBit (W * k + j)
      · simp [h8, h9] at hj
      · have := hCTb _ h9; rw [h8] at this; cases this
    · rfl
  have hpK : ∀ k < m, p k < 2 ^ K := fun k hk => by
    apply Nat.lt_pow_two_of_testBit; intro j hj
    cases h8 : (p k).testBit j
    · rfl
    · have := hpc k hk j h8
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hcK k) (Nat.pow_le_pow_right (by omega) hj))] at this; cases this
  have hone : ∀ k < m, ∀ a b, (p k).testBit a = true → (p k).testBit b = true → a = b := by
    intro k hk
    apply one_bit_slot (hpK k hk)
    intro j hj ⟨h8, h9⟩
    have b := congrArg (·.testBit (W * k + j)) h6
    simp only [Nat.testBit_and, Nat.zero_testBit] at b
    rw [hpb k hk j (by omega), h8, Bool.true_and, pack_mul] at b
    rw [ePk, pack_add, testBit_pack m (fun k hk => by have := hpK k hk; have : 2 ^ W = 2 * 2 ^ K := by { rw [hW, Nat.pow_succ']}; omega) hk (by omega), Nat.one_mul, h9] at b
    cases b
  -- suppose no literal of `F` is true
  apply Classical.byContradiction; intro hno
  have hFf : ∀ l, F.testBit l = true → lit σ l = false := fun l hl => by
    cases h8 : lit σ l
    · rfl
    · exact absurd ⟨l, hl, h8⟩ hno
  -- in every slot the true literal is the one in `p`
  have key : ∀ k < m, ∃ l, (p k).testBit l = true ∧ lit σ l = true := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk
      obtain ⟨l, hl, ht⟩ := hcs k hk
      have hlW : l < W := by
        rcases Nat.lt_or_ge l W with h | h
        · exact h
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hcW k hk) (Nat.pow_le_pow_right (by omega) h))] at hl; cases hl
      refine ⟨l, ?_, ht⟩
      rw [← hpb k hk l hlW, hPb, hCb k hk l hlW, hl]
      cases h8 : CT.testBit (W * k + l)
      · rfl
      · exfalso
        have b := congrArg (·.testBit (W * k + l)) h7
        simp only [Nat.testBit_and, Nat.testBit_or, h8, Bool.true_and, Bool.or_eq_true] at b
        rcases b with b | b
        · rw [pack_mul, testBit_pack m (fun _ _ => by rw [Nat.one_mul]; exact hF) hk hlW, Nat.one_mul] at b
          rw [hFf l b] at ht; cases ht
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at b
          obtain ⟨b1, b2⟩ := b
          have hk0 : 0 < k := by
            rcases Nat.eq_zero_or_pos k with h | h
            · subst h; omega
            · exact h
          have e3 : W * k + l - W = W * (k - 1) + l := by
            have : W * k = W * (k - 1) + W := by rw [← Nat.mul_succ]; congr 1; omega
            omega
          rw [e3] at b2
          obtain ⟨k', hk', b3⟩ := pre_bit W _ t _ l hlW b2
          obtain ⟨l', hl', ht'⟩ := ih k' (by omega) (by omega)
          rw [Nat.testBit_or, Bool.or_eq_true] at b3
          have hneg : (l' % 2 = 0 ∧ l = l' + 1) ∨ (l % 2 = 0 ∧ l' = l + 1) := by
            rcases b3 with b3 | b3
            · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Bool.and_eq_true] at b3
              obtain ⟨c1, c2, c3⟩ := b3
              rcases Nat.eq_zero_or_pos l with hz | hz
              · -- place 0 of a slot: the place before is the top of the slot below, where `E` is 0
                subst hz
                rcases Nat.eq_zero_or_pos k' with hz' | hz'
                · subst hz'; omega
                · have e4 : W * k' + 0 - 1 = W * (k' - 1) + (W - 1) := by
                    have : W * k' = W * (k' - 1) + W := by rw [← Nat.mul_succ]; congr 1; omega
                    omega
                  rw [e4] at c3; have := hE _ _ (by omega) c3; omega
              · have e4 : W * k' + l - 1 = W * k' + (l - 1) := by omega
                rw [e4] at c2 c3
                have h9 := (hE _ _ (by omega) c3).1
                rw [hpb k' (by omega) _ (by omega)] at c2
                have := hone k' (by omega) _ _ hl' c2
                left; omega
            · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at b3
              obtain ⟨c2, c3⟩ := b3
              have h9 := hE _ _ hlW c3
              rw [show 1 + (W * k' + l) = W * k' + (l + 1) by omega, hpb k' (by omega) _ (by omega)] at c2
              have := hone k' (by omega) _ _ hl' c2
              right; omega
          rw [lit_neg σ l' l hneg ht'] at ht; cases ht
  -- but the last slot has none
  obtain ⟨l, hl, _⟩ := key (m - 1) (by omega)
  have hlW : l < W := by
    rcases Nat.lt_or_ge l W with h | h
    · exact h
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hpW _ (by omega)) (Nat.pow_le_pow_right (by omega) h))] at hl; cases hl
  rw [← hpb (m - 1) (by omega) l hlW] at hl
  have b := congrArg (·.testBit l) h5
  simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at b
  rw [hl] at b; cases b

/-- If the clauses before `i` are true and the literals in `X` are false, the clauses before `e` are true. -/
theorem all_sound {W K M R E q Q Rq D X e : Nat} (g : Good W K M R E q Q Rq) (hX : X < 2 ^ K) (σ : Nat → Bool) (hXf : ∀ l, X.testBit l = true → lit σ l = false)
    (l : List Nat) : ∀ i, all W M R E q Q Rq D X e l i = true → (∀ k < i, Sat σ (cls W M D k)) → ∀ k < e, Sat σ (cls W M D k) := by
  induction l with
  | nil => intro i h hs; have : i = e := Nat.eq_of_beq_eq_true h; subst this; exact hs
  | cons x l ih =>
    intro i h hs
    have h' : (one W M R E q Q Rq D X i x && force (Nat.succ i) fun i => all W M R E q Q Rq D X e l i) = true := h
    rw [force_eq, Bool.and_eq_true] at h'
    obtain ⟨h1, h3⟩ := h'
    have h1' : (Nat.blt 0 (x &&& 255) && chk W M R E q Q Rq D (X ||| cls W M D i) i (x &&& 255) ((x >>> 8) &&& 255) (x >>> 16 >>> W) ((x >>> 16) &&& M)) = true := by
      rw [← h1]; unfold one; rw [force_eq, force_eq, force_eq]; rfl
    rw [Bool.and_eq_true] at h1'
    obtain ⟨h1, h2⟩ := h1'
    have hKW : 2 ^ K < 2 ^ W := by rw [g.hW]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hc : cls W M D i < 2 ^ K := by
      rw [g.hM]; show _ &&& _ < _; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    obtain ⟨b, hb, hbt⟩ := chk_sound g (Nat.lt_trans (Nat.or_lt_two_pow hX hc) hKW) (by simpa [Nat.blt_eq] using h1) h2 σ hs
    refine ih (i + 1) h3 fun k hk => ?_
    by_cases hki : k = i
    · subst hki
      rw [Nat.testBit_or, Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · rw [hXf b hb] at hbt; cases hbt
      · exact ⟨b, hb, hbt⟩
    · exact hs k (by omega)

end Rup
#print axioms Rup.all_sound
