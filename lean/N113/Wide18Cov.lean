import N113.Coverage

/-!
# Coverage: from the classes on eight vertices to the windows on nine

As `CovEval.lean` and `Coverage.lean`, with orders of 4-bit digits, table entries of 36 bits and hints `idx + flip * 2^18 + p * 2^19` of 56 bits
(`idx >= 262080`: the first `idx - 262080` vertices of the order `p` induce a regular graph that counts). Written by `gen/widecov18.py`.
-/

namespace N113.Wide18

open Finset RegularCert
open N46 (HoldsN nbit nbit_eq nbit_le tri pairs byteAt force force_eq land_shift_one entryAt tri_comm digits_lt digit_eq)

/-- 8-bit entries: `4 i` and `4 j` for the pair number `tri i j`; and `tri x y` at place `16 x + y`. -/
def hi4 : Nat := 0x20202020202020201c1c1c1c1c1c1c1818181818181414141414101010100c0c0c080804
def lo4 : Nat := 0x1c1814100c0804001814100c08040014100c080400100c0804000c080400080400040000
def triTab9 : Nat := 0x232221201f1e1d1c0000000000000023001b1a191817161500000000000000221b0014131211100f00000000000000211a14000e0d0c0b0a000000000000002019130e0009080706000000000000001f18120d0900050403000000000000001e17110c0805000201000000000000001d16100b0704020000000000000000001c150f0a0603010000

/-- Digit of an order. -/
def od (p s : Nat) : Nat := Nat.land (Nat.shiftRight p s) 15
def entry9 (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 36 i)) 68719476735

def pairBit9 (a p k : Nat) : Nat :=
  Nat.land (Nat.shiftRight a (byteAt triTab9 (Nat.add (Nat.mul 16 (od p (byteAt hi4 k))) (od p (byteAt lo4 k))))) 1

def relabel9 (a p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (pairBit9 a p n) n) (relabel9 a p n)

def orBits9 (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.lor (Nat.shiftLeft 1 (od p (Nat.mul 4 n))) (orBits9 p n)

/-- The number of neighbours of `i` among `0, .., n - 1`, without `i`. -/
def rowSum9 (c i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => Nat.add (bif Nat.beq i j then 0 else Nat.land (Nat.shiftRight c (byteAt triTab9 (Nat.add (Nat.mul 16 i) j))) 1) (rowSum9 c i j)

def regAll9 (c m d : Nat) : Nat → Bool
  | 0 => true
  | i+1 => Nat.beq (rowSum9 c i m) d && regAll9 c m d i

def okReg9 (allow : Nat → Nat → Bool) (N r m : Nat) : Bool :=
  Nat.ble m N && force (rowSum9 r 0 m) fun d => allow m d && regAll9 r m d m

def okEntry9 (sym : Bool) (T cnt N r i flip : Nat) : Bool :=
  Nat.blt i cnt && (bif Nat.beq flip 0 then Nat.beq r (entry9 T i) else
    sym && (Nat.blt (entry9 T i) (Nat.pow 2 (pairs N)) && Nat.beq (Nat.add r (entry9 T i)) (Nat.sub (Nat.pow 2 (pairs N)) 1)))

def okHint9 (allow : Nat → Nat → Bool) (sym : Bool) (T cnt N c h : Nat) : Bool :=
  force (Nat.land h 262143) fun i => force (Nat.shiftRight h 19) fun p => Nat.beq (orBits9 p N) (Nat.sub (Nat.pow 2 N) 1) &&
    force (relabel9 c p (pairs N)) fun r =>
      bif Nat.ble 262080 i then okReg9 allow N r (Nat.sub i 262080) else okEntry9 sym T cnt N r i (Nat.land (Nat.shiftRight h 18) 1)

/-- The extensions of `a` (`n` vertices) by the masks below `m`. -/
def okExt9 (allow : Nat → Nat → Bool) (sym : Bool) (T cnt n a H : Nat) : Nat → Bool
  | 0 => true
  | m+1 => force (Nat.add a (Nat.shiftLeft m (pairs n))) (fun c =>
      okHint9 allow sym T cnt (Nat.succ n) c (Nat.land (Nat.shiftRight H (Nat.mul 56 m)) 72057594037927935)) && okExt9 allow sym T cnt n a H m

def okClasses9 (allow : Nat → Nat → Bool) (sym : Bool) (T0 T cnt n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | s, H :: l => force (entryAt T0 s) (fun a => okExt9 allow sym T cnt n a H (Nat.pow 2 n)) && okClasses9 allow sym T0 T cnt n (Nat.succ s) l

variable {V : Type*} {allow : ℕ → ℕ → Bool} {sym : Bool}

/-! ## Relabelling -/

theorem tri_tab9 : ∀ x y : Fin 9, x ≠ y → byteAt triTab9 (16 * x + y) = tri x y := by decide +kernel

def hiN (k : ℕ) : ℕ := byteAt hi4 k / 4
def loN (k : ℕ) : ℕ := byteAt lo4 k / 4

theorem hiN_loN : ∀ k < 36, byteAt hi4 k = 4 * hiN k ∧ byteAt lo4 k = 4 * loN k := by decide +kernel
theorem pair_of_tri9 : ∀ x y : Fin 9, x ≠ y → tri x y < 36 ∧
    ((hiN (tri x y) = x ∧ loN (tri x y) = y) ∨ (hiN (tri x y) = y ∧ loN (tri x y) = x)) := by decide +kernel
theorem tri_lt9 : ∀ N : Fin 10, ∀ x y : Fin 9, x.val < N.val → y.val < N.val → x ≠ y → tri x y < pairs N := by decide +kernel

theorem relabel9_sum (a p n : ℕ) : relabel9 a p n = ∑ k ∈ range n, pairBit9 a p k * 2 ^ k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [relabel9, ih, sum_range_succ, add_comm (∑ _ ∈ _, _)]
    exact congrArg (· + _) (Nat.shiftLeft_eq _ _)

theorem pairBit9_eq (a p k : ℕ) : pairBit9 a p k = nbit a (byteAt triTab9 (16 * od p (byteAt hi4 k) + od p (byteAt lo4 k))) := land_shift_one _ _

theorem pairBit9_lt (a p k : ℕ) : pairBit9 a p k < 2 := by rw [pairBit9_eq]; exact Nat.lt_succ_of_le (nbit_le _ _)

theorem relabel9_lt (a p n : ℕ) : relabel9 a p n < 2 ^ n := by rw [relabel9_sum]; exact digits_lt _ (pairBit9_lt a p) n

theorem nbit_relabel9 (a p : ℕ) {n k : ℕ} (h : k < n) : nbit (relabel9 a p n) k = pairBit9 a p k := by
  rw [nbit_eq, relabel9_sum]; exact digit_eq _ (pairBit9_lt a p) h

theorem nbit_relabel9_tri (a p : ℕ) {n : ℕ} {x y : Fin 9} (h : x ≠ y) (hn : tri x y < n) (hx : od p (4 * x) < 9) (hy : od p (4 * y) < 9)
    (hd : od p (4 * x) ≠ od p (4 * y)) : nbit (relabel9 a p n) (tri x y) = nbit a (tri (od p (4 * x)) (od p (4 * y))) := by
  obtain ⟨lt, c⟩ := pair_of_tri9 x y h
  obtain ⟨h1, h2⟩ := hiN_loN _ lt
  have tt : ∀ i j : ℕ, i < 9 → j < 9 → i ≠ j → byteAt triTab9 (16 * i + j) = tri i j := fun i j hi hj hij =>
    tri_tab9 ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hij)
  rw [nbit_relabel9 a p hn, pairBit9_eq, h1, h2]
  rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c1, c2]
  · rw [tt _ _ hx hy hd]
  · rw [tt _ _ hy hx hd.symm, tri_comm]

theorem testBit_orBits9 (p n i : ℕ) : (orBits9 p n).testBit i = true ↔ ∃ k < n, od p (4 * k) = i := by
  induction n with
  | zero => simp [orBits9]
  | succ n ih =>
    have e : orBits9 p (n + 1) = 1 <<< od p (4 * n) ||| orBits9 p n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact .inr ⟨k, hk, h⟩
      · exact .inl h

/-- The digits of `p` are an order of `0, .., N - 1`. -/
theorem order_of_orBits9 {p N : ℕ} (h : orBits9 p N = 2 ^ N - 1) :
    ∃ σ : Fin N → Fin N, Function.Injective σ ∧ ∀ i, (σ i).val = od p (4 * i) := by
  have lt : ∀ i : Fin N, od p (4 * i) < N := fun i => by
    have := (testBit_orBits9 p N (od p (4 * i))).2 ⟨i, i.2, rfl⟩
    rw [h, Nat.testBit_two_pow_sub_one] at this
    simpa using this
  refine ⟨fun i => ⟨_, lt i⟩, Finite.injective_iff_surjective.2 fun j => ?_, fun i => rfl⟩
  obtain ⟨k, hk, e⟩ := (testBit_orBits9 p N j).1 (by rw [h, Nat.testBit_two_pow_sub_one]; simp)
  exact ⟨⟨k, hk⟩, Fin.ext e⟩

/-! ## The step -/

theorem regAll9_spec {c m d n : ℕ} (h : regAll9 c m d n = true) : ∀ i < n, rowSum9 c i m = d := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [regAll9, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · exact Nat.eq_of_beq_eq_true h.1

theorem rowSum9_eq (c i n : ℕ) (hi : i < 9) (hn : n ≤ 9) :
    rowSum9 c i n = ∑ j ∈ range n, if i = j then 0 else nbit c (tri i j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih (by omega), rowSum9, add_comm (rowSum9 c i n)]
    refine congrArg (· + rowSum9 c i n) ?_
    by_cases e : i = n
    · subst e; simp
    · have b : Nat.beq i n = false := Bool.eq_false_iff.2 fun h => e (Nat.eq_of_beq_eq_true h)
      rw [b, if_neg e, cond_false, land_shift_one]
      exact congrArg (nbit c) (tri_tab9 ⟨i, hi⟩ ⟨n, by omega⟩ (by simpa using e))

theorem bad_of_okReg9 {G : SimpleGraph V} {N r m : ℕ} (hN : N ≤ 9) {f : Fin N → V} (hf : Function.Injective f) (hr : HoldsN G f r)
    (h : okReg9 allow N r m = true) : Bad allow G := by
  classical
  rw [okReg9, force_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨le, al, reg⟩ := h
  have le : m ≤ N := Nat.le_of_ble_eq_true le
  let e : Fin m → V := fun j => f ⟨j, by omega⟩
  have he : Function.Injective e := fun a b hab => by simpa [Fin.ext_iff] using hf hab
  refine ⟨univ.image e, rowSum9 r 0 m, by rw [card_image_of_injective _ he]; simpa using al, ?_⟩
  intro v hv
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  rw [← regAll9_spec reg i i.2, rowSum9_eq r i m (by omega) (by omega), Finset.sum_range fun j => if (i : ℕ) = j then 0 else nbit r (tri i j)]
  have : ((univ.image e).filter (G.Adj (e i))).card = ∑ j : Fin m, if G.Adj (e i) (e j) then 1 else 0 := by
    rw [filter_image, card_image_of_injective _ he, card_filter]
  refine Eq.trans ?_ (this.trans (sum_congr rfl fun j _ => ?_))
  · congr
  · by_cases q : i = j
    · subst q; simp
    · have ne : (i : ℕ) ≠ j := fun h => q (Fin.ext h)
      rw [if_neg ne]
      have := hr ⟨i, by omega⟩ ⟨j, by omega⟩ (by simpa [Fin.ext_iff] using ne)
      have le := nbit_le r (tri i j)
      split_ifs with z
      · exact (this.2 z).symm
      · have : nbit r (tri i j) ≠ 1 := fun y => z (this.1 y)
        omega

/-- Some order of the vertices of `e` is entry `i` of `T` (36 bits each). -/
def Entry9 (G : SimpleGraph V) (T cnt : ℕ) {n : ℕ} (e : Fin n → V) : Prop :=
  ∃ i < cnt, ∃ e' : Fin n → V, Function.Injective e' ∧ (∀ v, (∃ x, e' x = v) ↔ ∃ x, e x = v) ∧
    entry9 T i < 2 ^ pairs n ∧ HoldsN G e' (entry9 T i)

def Cov9 (allow : ℕ → ℕ → Bool) (sym : Bool) (G : SimpleGraph V) (n T cnt : ℕ) : Prop :=
  ∀ e : Fin n → V, Function.Injective e → Bad allow G ∨ Entry9 G T cnt e ∨ (sym = true ∧ Entry9 Gᶜ T cnt e)

theorem holds_compl9 {G : SimpleGraph V} {N r t : ℕ} (hN : N ≤ 9) {f : Fin N → V} (hf : Function.Injective f) (hr : HoldsN G f r)
    (lt : r < 2 ^ pairs N) (h : r + t = 2 ^ pairs N - 1) : HoldsN Gᶜ f t := by
  intro x y ne
  have k : tri x y < pairs N :=
    tri_lt9 ⟨N, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ x.2 y.2 (by simpa [Fin.ext_iff] using ne)
  have e : t = 2 ^ pairs N - (r + 1) := by omega
  have b : nbit t (tri x y) = 1 ↔ ¬ nbit r (tri x y) = 1 := by
    unfold nbit
    rw [e, Nat.testBit_two_pow_sub_succ lt]
    cases r.testBit (tri x y) <;> simp [k]
  rw [b, hr x y ne, SimpleGraph.compl_adj]
  exact ⟨fun h => ⟨fun z => ne (hf z), h⟩, fun h => h.2⟩

theorem okHint9_spec {G : SimpleGraph V} {T cnt N c h : ℕ} (hN : N ≤ 9) (ok : okHint9 allow sym T cnt N c h = true)
    {f : Fin N → V} (hf : Function.Injective f) (hc : HoldsN G f c) :
    Bad allow G ∨ Entry9 G T cnt f ∨ (sym = true ∧ Entry9 Gᶜ T cnt f) := by
  rw [okHint9, force_eq, force_eq, Bool.and_eq_true, force_eq] at ok
  generalize Nat.shiftRight h 19 = p at ok
  obtain ⟨o, ok⟩ := ok
  obtain ⟨σ, inj, hσ⟩ := order_of_orBits9 (Nat.eq_of_beq_eq_true o)
  have lt := relabel9_lt c p (pairs N)
  have hr : HoldsN G (f ∘ σ) (relabel9 c p (pairs N)) := fun x y ne => by
    have ne' : σ x ≠ σ y := inj.ne ne
    have k : tri x y < pairs N :=
      tri_lt9 ⟨N, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ x.2 y.2 (by simpa [Fin.ext_iff] using ne)
    have := nbit_relabel9_tri c p (n := pairs N) (x := ⟨x, by omega⟩) (y := ⟨y, by omega⟩) (by simpa [Fin.ext_iff] using ne) k
      (by have := hσ x; have := (σ x).isLt; dsimp only; omega) (by have := hσ y; have := (σ y).isLt; dsimp only; omega)
      (by have := hσ x; have := hσ y; have : (σ x).val ≠ (σ y).val := fun h => ne' (Fin.ext h); dsimp only; omega)
    rw [show tri x y = tri (⟨x, by omega⟩ : Fin 9) (⟨y, by omega⟩ : Fin 9) from rfl, this, ← hσ, ← hσ]
    exact hc _ _ ne'
  have ran : ∀ v, (∃ x, (f ∘ σ) x = v) ↔ ∃ x, f x = v := fun v => by
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨σ x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := Finite.injective_iff_surjective.1 inj x
      exact ⟨y, rfl⟩
  generalize relabel9 c p (pairs N) = r at ok lt hr
  generalize Nat.land h 262143 = i at ok
  generalize Nat.land (Nat.shiftRight h 18) 1 = flip at ok
  cases q : Nat.ble 262080 i with
  | true => rw [q, cond_true] at ok; exact .inl (bad_of_okReg9 hN (hf.comp inj) hr ok)
  | false =>
    right
    rw [q, cond_false, okEntry9, Bool.and_eq_true] at ok
    have hi : i < cnt := Nat.le_of_ble_eq_true ok.1
    have ok := ok.2
    cases z : Nat.beq flip 0 with
    | true =>
      rw [z, cond_true] at ok
      have b := Nat.eq_of_beq_eq_true ok
      exact .inl ⟨i, hi, f ∘ σ, hf.comp inj, ran, b ▸ lt, b ▸ hr⟩
    | false =>
      rw [z, cond_false, Bool.and_eq_true, Bool.and_eq_true] at ok
      exact .inr ⟨ok.1, i, hi, f ∘ σ, hf.comp inj, ran, Nat.le_of_ble_eq_true ok.2.1,
        holds_compl9 hN (hf.comp inj) hr lt (Nat.eq_of_beq_eq_true ok.2.2)⟩

theorem okExt9_spec {T cnt n a H M : ℕ} (h : okExt9 allow sym T cnt n a H M = true) :
    ∀ m < M, ∃ q, okHint9 allow sym T cnt (n + 1) (a + m * 2 ^ pairs n) q = true := by
  induction M with
  | zero => intro m hm; omega
  | succ M ih =>
    rw [okExt9, force_eq, Bool.and_eq_true] at h
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact ih h.2 m hm
    · have e : Nat.add a (Nat.shiftLeft m (pairs n)) = a + m * 2 ^ pairs n := congrArg (a + ·) (Nat.shiftLeft_eq _ _)
      rw [e] at h
      exact ⟨_, h.1⟩

def Settled9 (allow : ℕ → ℕ → Bool) (sym : Bool) (T0 T cnt n i : ℕ) : Prop :=
  ∀ m < 2 ^ n, ∃ q, okHint9 allow sym T cnt (n + 1) (entryAt T0 i + m * 2 ^ pairs n) q = true

theorem okClasses9_spec {T0 T cnt n : ℕ} {l : List ℕ} {s : ℕ} (h : okClasses9 allow sym T0 T cnt n s l = true) :
    ∀ i, s ≤ i → i < s + l.length → Settled9 allow sym T0 T cnt n i := by
  induction l generalizing s with
  | nil => intro i h1 h2; simp at h2; omega
  | cons H l ih =>
    rw [okClasses9, force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact okExt9_spec h.1
    · exact ih h.2 i h1 (by simp only [List.length_cons] at h2; omega)

/-- One more vertex, for a list whose first `n` vertices are an entry of the table. -/
theorem step_core9 {G : SimpleGraph V} {n T0 c0 T cnt : ℕ} (hn : n + 1 ≤ 9) (ok : ∀ i < c0, Settled9 allow sym T0 T cnt n i)
    {e : Fin (n + 1) → V} (he : Function.Injective e) (en : Entry G T0 c0 fun x : Fin n => e x.castSucc) :
    Bad allow G ∨ Entry9 G T cnt e ∨ (sym = true ∧ Entry9 Gᶜ T cnt e) := by
  classical
  obtain ⟨i, hi, e', inj', ran, lt, hold⟩ := en
  let v := e (Fin.last n)
  have new : ∀ x, e' x ≠ v := fun x h => by
    obtain ⟨y, hy⟩ := (ran v).1 ⟨x, h⟩
    exact (Fin.castSucc_lt_last y).ne (he hy)
  let f : Fin (n + 1) → V := Fin.snoc e' v
  have fc : ∀ x : Fin n, f x.castSucc = e' x := fun x => Fin.snoc_castSucc (α := fun _ => V) v e' x
  have fl : f (Fin.last n) = v := Fin.snoc_last (α := fun _ => V) v e'
  have hf : Function.Injective f := by
    intro a b
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
    · intro _; rfl
    · rw [fc, fl]; exact fun h => absurd h.symm (new b)
    · rw [fc, fl]; exact fun h => absurd h (new a)
    · rw [fc, fc]; exact fun h => congrArg _ (inj' h)
  let g : ℕ → ℕ := fun x => if h : x < n then (if G.Adj v (e' ⟨x, h⟩) then 1 else 0) else 0
  have hg : ∀ x, g x < 2 := fun x => by dsimp only [g]; split_ifs <;> omega
  let m := ∑ x ∈ range n, g x * 2 ^ x
  have hm : m < 2 ^ n := N46.digits_lt g hg n
  obtain ⟨q, hq⟩ := ok i hi m hm
  have old : ∀ k < pairs n, nbit (entryAt T0 i + m * 2 ^ pairs n) k = nbit (entryAt T0 i) k := fun k hk => by
    unfold nbit; rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ lt, if_pos hk]
  have nw : ∀ x : Fin n, nbit (entryAt T0 i + m * 2 ^ pairs n) (tri n x) = 1 ↔ G.Adj v (e' x) := fun x => by
    have : nbit (entryAt T0 i + m * 2 ^ pairs n) (tri n x) = nbit m x := by
      unfold nbit
      rw [add_comm, mul_comm, N46.tri_last x.2, Nat.testBit_two_pow_mul_add _ lt, if_neg (by omega), Nat.add_sub_cancel_left]
    rw [this, N46.nbit_eq, N46.digit_eq g hg x.2]
    simp [g]
  have hold' : HoldsN G f (entryAt T0 i + m * 2 ^ pairs n) := by
    intro a b
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
    · intro h; exact absurd rfl h
    · intro _; rw [fc, fl]; exact nw b
    · intro _; rw [fc, fl, N46.tri_comm, G.adj_comm]; exact nw a
    · intro h
      have ne : a ≠ b := fun z => h (congrArg _ z)
      have t : tri a b < pairs n :=
        tri_lt9 ⟨n, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ a.2 b.2 (by simpa [Fin.ext_iff] using ne)
      rw [fc, fc]
      exact (iff_of_eq (congrArg (· = 1) (old _ t))).trans (hold a b ne)
  have same : ∀ w, (∃ x, f x = w) ↔ ∃ x, e x = w := by
    intro w
    constructor
    · rintro ⟨x, rfl⟩
      refine Fin.lastCases ⟨Fin.last n, fl.symm⟩ (fun x => ?_) x
      obtain ⟨y, hy⟩ := (ran (e' x)).1 ⟨x, rfl⟩
      exact ⟨y.castSucc, by rw [fc]; exact hy⟩
    · rintro ⟨x, rfl⟩
      refine Fin.lastCases ⟨Fin.last n, fl⟩ (fun x => ?_) x
      obtain ⟨y, hy⟩ := (ran (e x.castSucc)).2 ⟨x, rfl⟩
      exact ⟨y.castSucc, by rw [fc]; exact hy⟩
  have move : ∀ G' : SimpleGraph V, Entry9 G' T cnt f → Entry9 G' T cnt e := fun G' ⟨j, hj, e2, h1, h2, h3, h4⟩ =>
    ⟨j, hj, e2, h1, fun w => (h2 w).trans (same w), h3, h4⟩
  rcases okHint9_spec hn hq hf hold' with r | r | ⟨s, r⟩
  · exact .inl r
  · exact .inr (.inl (move _ r))
  · exact .inr (.inr ⟨s, move _ r⟩)

theorem step9 {G : SimpleGraph V} (comp : sym = true → Bad allow Gᶜ → Bad allow G) {n T0 c0 T cnt : ℕ} (hn : n + 1 ≤ 9)
    (cov : Cov allow sym G n T0 c0) (ok : ∀ i < c0, Settled9 allow sym T0 T cnt n i) : Cov9 allow sym G (n + 1) T cnt := by
  intro e he
  rcases cov (fun x => e x.castSucc) (fun a b h => Fin.castSucc_injective n (he h)) with r | en | ⟨s, en⟩
  · exact .inl r
  · exact step_core9 hn ok he en
  · rcases step_core9 hn ok he en with r | r | ⟨-, r⟩
    · exact .inl (comp s r)
    · exact .inr (.inr ⟨s, r⟩)
    · rw [compl_compl] at r; exact .inr (.inl r)

end N113.Wide18
