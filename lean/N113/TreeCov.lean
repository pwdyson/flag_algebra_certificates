import N113.Coverage

/-!
# Coverage by decision trees, up to 13 vertices

As `NineCov.lean` with entries of 72 bits. The neighbours of the new vertex are decided one by one: after `k` of them, the first `k` old vertices and the new one are a graph on `k + 1`
vertices, and a regular set of it that counts closes the branch. Written by `gen/treecov.py`.
-/

namespace N113.Tree

open Finset RegularCert
open N46 (HoldsN nbit nbit_eq nbit_le tri pairs byteAt force force_eq land_shift_one entryAt tri_comm digits_lt digit_eq)

/-- 8-bit entries: `4 i` and `4 j` for the pair number `tri i j`; and `tri x y` at place `16 x + y`. -/
def hi4 : Nat := 0x3030303030303030303030302c2c2c2c2c2c2c2c2c2c2c2828282828282828282824242424242424242420202020202020201c1c1c1c1c1c1c1818181818181414141414101010100c0c0c080804
def lo4 : Nat := 0x2c2824201c1814100c0804002824201c1814100c08040024201c1814100c080400201c1814100c0804001c1814100c0804001814100c08040014100c080400100c0804000c080400080400040000
def triTab9 : Nat := 0x4d4c4b4a49484746454443420000004d0041403f3e3d3c3b3a3938370000004c4100363534333231302f2e2d0000004b4036002c2b2a2928272625240000004a3f352c00232221201f1e1d1c000000493e342b23001b1a1918171615000000483d332a221b0014131211100f000000473c3229211a14000e0d0c0b0a000000463b31282019130e0009080706000000453a30271f18120d090005040300000044392f261e17110c080500020100000043382e251d16100b070402000000000042372d241c150f0a0603010000

/-- Digit of an order. -/
def od (p s : Nat) : Nat := Nat.land (Nat.shiftRight p s) 15
def entry9 (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 72 i)) 4722366482869645213695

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
  force (Nat.land h 65535) fun i => force (Nat.shiftRight h 17) fun p => Nat.beq (orBits9 p N) (Nat.sub (Nat.pow 2 N) 1) &&
    force (relabel9 c p (pairs N)) fun r =>
      bif Nat.ble 65520 i then okReg9 allow N r (Nat.sub i 65520) else okEntry9 sym T cnt N r i (Nat.land (Nat.shiftRight h 16) 1)

/-- Decision tree: `j` neighbours still to decide, the first `k` are in the mask `P`; `H` is a list of hints of 80 bits (4 bits: the depth of the leaf), read from the low end;
`cont` gets the hints that are left. -/
def okT (allow : Nat → Nat → Bool) (sym : Bool) (T cnt n a : Nat) : Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, P, H, cont => force (Nat.add a (Nat.shiftLeft P (pairs n))) (fun c => okHint9 allow sym T cnt (Nat.succ n) c (Nat.shiftRight (Nat.land H 1208925819614629174706175) 4)) &&
      force (Nat.shiftRight H 80) cont
  | j+1, k, P, H, cont => bif Nat.beq (Nat.land H 15) k then
        force (Nat.add (Nat.mod a (Nat.pow 2 (pairs k))) (Nat.shiftLeft P (pairs k))) (fun c =>
          okHint9 allow sym T 0 (Nat.succ k) c (Nat.shiftRight (Nat.land H 1208925819614629174706175) 4)) && force (Nat.shiftRight H 80) cont
      else okT allow sym T cnt n a j (Nat.succ k) P H (fun H' => force (Nat.add P (Nat.pow 2 k)) (fun P' => okT allow sym T cnt n a j (Nat.succ k) P' H' cont))

def okClasses9 (allow : Nat → Nat → Bool) (sym : Bool) (T0 T cnt n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | s, H :: l => force (entry9 T0 s) (fun a => okT allow sym T cnt n a n 0 0 H (fun _ => true)) && okClasses9 allow sym T0 T cnt n (Nat.succ s) l

variable {V : Type*} {allow : ℕ → ℕ → Bool} {sym : Bool}

/-! ## Relabelling -/

theorem tri_tab9 : ∀ x y : Fin 13, x ≠ y → byteAt triTab9 (16 * x + y) = tri x y := by decide +kernel

def hiN (k : ℕ) : ℕ := byteAt hi4 k / 4
def loN (k : ℕ) : ℕ := byteAt lo4 k / 4

theorem hiN_loN : ∀ k < 78, byteAt hi4 k = 4 * hiN k ∧ byteAt lo4 k = 4 * loN k := by decide +kernel
theorem pair_of_tri9 : ∀ x y : Fin 13, x ≠ y → tri x y < 78 ∧
    ((hiN (tri x y) = x ∧ loN (tri x y) = y) ∨ (hiN (tri x y) = y ∧ loN (tri x y) = x)) := by decide +kernel
theorem tri_lt9 : ∀ N : Fin 14, ∀ x y : Fin 13, x.val < N.val → y.val < N.val → x ≠ y → tri x y < pairs N := by decide +kernel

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

theorem nbit_relabel9_tri (a p : ℕ) {n : ℕ} {x y : Fin 13} (h : x ≠ y) (hn : tri x y < n) (hx : od p (4 * x) < 13) (hy : od p (4 * y) < 13)
    (hd : od p (4 * x) ≠ od p (4 * y)) : nbit (relabel9 a p n) (tri x y) = nbit a (tri (od p (4 * x)) (od p (4 * y))) := by
  obtain ⟨lt, c⟩ := pair_of_tri9 x y h
  obtain ⟨h1, h2⟩ := hiN_loN _ lt
  have tt : ∀ i j : ℕ, i < 13 → j < 13 → i ≠ j → byteAt triTab9 (16 * i + j) = tri i j := fun i j hi hj hij =>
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

theorem rowSum9_eq (c i n : ℕ) (hi : i < 13) (hn : n ≤ 13) :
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

theorem bad_of_okReg9 {G : SimpleGraph V} {N r m : ℕ} (hN : N ≤ 13) {f : Fin N → V} (hf : Function.Injective f) (hr : HoldsN G f r)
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

/-- Some order of the vertices of `e` is entry `i` of `T` (72 bits each). -/
def Entry9 (G : SimpleGraph V) (T cnt : ℕ) {n : ℕ} (e : Fin n → V) : Prop :=
  ∃ i < cnt, ∃ e' : Fin n → V, Function.Injective e' ∧ (∀ v, (∃ x, e' x = v) ↔ ∃ x, e x = v) ∧
    entry9 T i < 2 ^ pairs n ∧ HoldsN G e' (entry9 T i)

def Cov9 (allow : ℕ → ℕ → Bool) (sym : Bool) (G : SimpleGraph V) (n T cnt : ℕ) : Prop :=
  ∀ e : Fin n → V, Function.Injective e → Bad allow G ∨ Entry9 G T cnt e ∨ (sym = true ∧ Entry9 Gᶜ T cnt e)

theorem holds_compl9 {G : SimpleGraph V} {N r t : ℕ} (hN : N ≤ 13) {f : Fin N → V} (hf : Function.Injective f) (hr : HoldsN G f r)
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

theorem okHint9_spec {G : SimpleGraph V} {T cnt N c h : ℕ} (hN : N ≤ 13) (ok : okHint9 allow sym T cnt N c h = true)
    {f : Fin N → V} (hf : Function.Injective f) (hc : HoldsN G f c) :
    Bad allow G ∨ Entry9 G T cnt f ∨ (sym = true ∧ Entry9 Gᶜ T cnt f) := by
  rw [okHint9, force_eq, force_eq, Bool.and_eq_true, force_eq] at ok
  generalize Nat.shiftRight h 17 = p at ok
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
    rw [show tri x y = tri (⟨x, by omega⟩ : Fin 13) (⟨y, by omega⟩ : Fin 13) from rfl, this, ← hσ, ← hσ]
    exact hc _ _ ne'
  have ran : ∀ v, (∃ x, (f ∘ σ) x = v) ↔ ∃ x, f x = v := fun v => by
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨σ x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := Finite.injective_iff_surjective.1 inj x
      exact ⟨y, rfl⟩
  generalize relabel9 c p (pairs N) = r at ok lt hr
  generalize Nat.land h 65535 = i at ok
  generalize Nat.land (Nat.shiftRight h 16) 1 = flip at ok
  cases q : Nat.ble 65520 i with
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

/-- The extension of `a` by the mask `m` is settled: by a hint for the whole graph, or by a regular set of the first `k` vertices and the new one. -/
def Good (allow : ℕ → ℕ → Bool) (sym : Bool) (T cnt n a m : ℕ) : Prop :=
  (∃ q, okHint9 allow sym T cnt (n + 1) (a + m * 2 ^ pairs n) q = true) ∨
    ∃ k < n, ∃ q, okHint9 allow sym T 0 (k + 1) (a % 2 ^ pairs k + m % 2 ^ k * 2 ^ pairs k) q = true

theorem okT_spec {T cnt n a : ℕ} : ∀ (j k P H : ℕ) (cont : ℕ → Bool), k + j = n → okT allow sym T cnt n a j k P H cont = true →
    (∀ m < 2 ^ n, m % 2 ^ k = P → Good allow sym T cnt n a m) ∧ ∃ H', cont H' = true := by
  intro j
  induction j with
  | zero =>
    intro k P H cont hk h
    rw [okT, Bool.and_eq_true, force_eq, force_eq] at h
    refine ⟨fun m hm hP => .inl ⟨Nat.shiftRight (Nat.land H 1208925819614629174706175) 4, ?_⟩, _, h.2⟩
    · have e : Nat.add a (Nat.shiftLeft P (pairs n)) = a + m * 2 ^ pairs n := by
        obtain rfl : k = n := by omega
        rw [← hP, Nat.mod_eq_of_lt hm]
        exact congrArg (a + ·) (Nat.shiftLeft_eq _ _)
      rw [← e]; exact h.1
  | succ j ih =>
    intro k P H cont hk h
    rw [okT] at h
    cases z : Nat.beq (Nat.land H 15) k with
    | true =>
      rw [z, cond_true, Bool.and_eq_true, force_eq, force_eq] at h
      refine ⟨fun m hm hP => .inr ⟨k, by omega, Nat.shiftRight (Nat.land H 1208925819614629174706175) 4, ?_⟩, _, h.2⟩
      · have e : Nat.add (Nat.mod a (Nat.pow 2 (pairs k))) (Nat.shiftLeft P (pairs k)) = a % 2 ^ pairs k + m % 2 ^ k * 2 ^ pairs k := by
          rw [hP]; exact congrArg (a % 2 ^ pairs k + ·) (Nat.shiftLeft_eq _ _)
        rw [← e]; exact h.1
    | false =>
      rw [z, cond_false] at h
      obtain ⟨l, H', h'⟩ := ih (k + 1) P H _ (by omega) h
      rw [force_eq] at h'
      obtain ⟨r, last⟩ := ih (k + 1) _ H' cont (by omega) h'
      refine ⟨fun m hm hP => ?_, last⟩
      have s : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * (m / 2 ^ k % 2) := Nat.mod_pow_succ
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with q | q
      · exact l m hm (by rw [s, q, hP]; simp)
      · exact r m hm (by rw [s, q, hP, Nat.mul_one]; rfl)

def Settled9 (allow : ℕ → ℕ → Bool) (sym : Bool) (T0 T cnt n i : ℕ) : Prop := ∀ m < 2 ^ n, Good allow sym T cnt n (entry9 T0 i) m

theorem okClasses9_spec {T0 T cnt n : ℕ} {l : List ℕ} {s : ℕ} (h : okClasses9 allow sym T0 T cnt n s l = true) :
    ∀ i, s ≤ i → i < s + l.length → Settled9 allow sym T0 T cnt n i := by
  induction l generalizing s with
  | nil => intro i h1 h2; simp at h2; omega
  | cons H l ih =>
    rw [okClasses9, force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact fun m hm => (okT_spec n 0 0 H _ (by omega) h.1).1 m hm (by simp [Nat.mod_one])
    · exact ih h.2 i h1 (by simp only [List.length_cons] at h2; omega)

/-- A list of vertices and one more: the code with the mask of its neighbours. -/
theorem holds_snoc {G : SimpleGraph V} {n a m : ℕ} (hn : n ≤ 13) (lt : a < 2 ^ pairs n) {e' : Fin n → V} (hold : HoldsN G e' a) {v : V}
    (hm : ∀ x : Fin n, nbit m x = 1 ↔ G.Adj v (e' x)) : HoldsN G (Fin.snoc e' v : Fin (n + 1) → V) (a + m * 2 ^ pairs n) := by
  let f : Fin (n + 1) → V := Fin.snoc e' v
  have fc : ∀ x : Fin n, f x.castSucc = e' x := fun x => Fin.snoc_castSucc (α := fun _ => V) v e' x
  have fl : f (Fin.last n) = v := Fin.snoc_last (α := fun _ => V) v e'
  have old : ∀ k < pairs n, nbit (a + m * 2 ^ pairs n) k = nbit a k := fun k hk => by
    unfold nbit; rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ lt, if_pos hk]
  have nw : ∀ x : Fin n, nbit (a + m * 2 ^ pairs n) (tri n x) = 1 ↔ G.Adj v (e' x) := fun x => by
    have : nbit (a + m * 2 ^ pairs n) (tri n x) = nbit m x := by
      unfold nbit
      rw [add_comm, mul_comm, N46.tri_last x.2, Nat.testBit_two_pow_mul_add _ lt, if_neg (by omega), Nat.add_sub_cancel_left]
    rw [this, hm]
  change HoldsN G f _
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

theorem snoc_injective {n : ℕ} {e' : Fin n → V} (inj : Function.Injective e') {v : V} (new : ∀ x, e' x ≠ v) :
    Function.Injective (Fin.snoc e' v : Fin (n + 1) → V) := by
  let f : Fin (n + 1) → V := Fin.snoc e' v
  have fc : ∀ x : Fin n, f x.castSucc = e' x := fun x => Fin.snoc_castSucc (α := fun _ => V) v e' x
  have fl : f (Fin.last n) = v := Fin.snoc_last (α := fun _ => V) v e'
  change Function.Injective f
  intro a b
  refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
  · intro _; rfl
  · rw [fc, fl]; exact fun h => absurd h.symm (new b)
  · rw [fc, fl]; exact fun h => absurd h (new a)
  · rw [fc, fc]; exact fun h => congrArg _ (inj h)

/-- One more vertex, for a list whose first `n` vertices are an entry of the table. -/
theorem step_core9 {G : SimpleGraph V} {n T0 c0 T cnt : ℕ} (hn : n + 1 ≤ 13) (ok : ∀ i < c0, Settled9 allow sym T0 T cnt n i)
    {e : Fin (n + 1) → V} (he : Function.Injective e) (en : Entry9 G T0 c0 fun x : Fin n => e x.castSucc) :
    Bad allow G ∨ Entry9 G T cnt e ∨ (sym = true ∧ Entry9 Gᶜ T cnt e) := by
  classical
  obtain ⟨i, hi, e', inj', ran, lt, hold⟩ := en
  let v := e (Fin.last n)
  have new : ∀ x, e' x ≠ v := fun x h => by
    obtain ⟨y, hy⟩ := (ran v).1 ⟨x, h⟩
    exact (Fin.castSucc_lt_last y).ne (he hy)
  let g : ℕ → ℕ := fun x => if h : x < n then (if G.Adj v (e' ⟨x, h⟩) then 1 else 0) else 0
  have hg : ∀ x, g x < 2 := fun x => by dsimp only [g]; split_ifs <;> omega
  let m := ∑ x ∈ range n, g x * 2 ^ x
  have hm : m < 2 ^ n := N46.digits_lt g hg n
  have nb : ∀ x : Fin n, nbit m x = 1 ↔ G.Adj v (e' x) := fun x => by
    rw [N46.nbit_eq, N46.digit_eq g hg x.2]
    simp [g]
  rcases ok i hi m hm with ⟨q, hq⟩ | ⟨k, hk, q, hq⟩
  · let f : Fin (n + 1) → V := Fin.snoc e' v
    have fc : ∀ x : Fin n, f x.castSucc = e' x := fun x => Fin.snoc_castSucc (α := fun _ => V) v e' x
    have fl : f (Fin.last n) = v := Fin.snoc_last (α := fun _ => V) v e'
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
    rcases okHint9_spec hn hq (snoc_injective inj' new) (holds_snoc (by omega) lt hold nb) with r | r | ⟨s, r⟩
    · exact .inl r
    · exact .inr (.inl (move _ r))
    · exact .inr (.inr ⟨s, move _ r⟩)
  · let c : Fin k → Fin n := Fin.castLE hk.le
    have hc : Function.Injective c := Fin.castLE_injective hk.le
    have hold' : HoldsN G (e' ∘ c) (entry9 T0 i % 2 ^ pairs k) := fun x y ne => by
      have t : tri x y < pairs k :=
        tri_lt9 ⟨k, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ x.2 y.2 (by simpa [Fin.ext_iff] using ne)
      have z : nbit (entry9 T0 i % 2 ^ pairs k) (tri x y) = nbit (entry9 T0 i) (tri x y) := by
        unfold nbit; rw [Nat.testBit_mod_two_pow]; simp [t]
      rw [z]
      exact hold (c x) (c y) (hc.ne ne)
    have nb' : ∀ x : Fin k, nbit (m % 2 ^ k) x = 1 ↔ G.Adj v ((e' ∘ c) x) := fun x => by
      have z : nbit (m % 2 ^ k) x = nbit m x := by
        unfold nbit; rw [Nat.testBit_mod_two_pow]; simp
      rw [z]
      exact nb (c x)
    rcases okHint9_spec (by omega) hq (snoc_injective (inj'.comp hc) (fun x => new (c x)))
      (holds_snoc (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _)) hold' nb') with r | ⟨j, hj, -⟩ | ⟨-, j, hj, -⟩
    · exact .inl r
    · exact absurd hj (Nat.not_lt_zero j)
    · exact absurd hj (Nat.not_lt_zero j)

theorem Cov9.one (G : SimpleGraph V) {T : ℕ} (h : entry9 T 0 < 2 ^ pairs 1) : Cov9 allow sym G 1 T 1 := fun e he =>
  .inr (.inl ⟨0, by norm_num, e, he, fun _ => Iff.rfl, h, fun x y h => absurd (Subsingleton.elim x y) h⟩)

theorem step9 {G : SimpleGraph V} (comp : sym = true → Bad allow Gᶜ → Bad allow G) {n T0 c0 T cnt : ℕ} (hn : n + 1 ≤ 13)
    (cov : Cov9 allow sym G n T0 c0) (ok : ∀ i < c0, Settled9 allow sym T0 T cnt n i) : Cov9 allow sym G (n + 1) T cnt := by
  intro e he
  rcases cov (fun x => e x.castSucc) (fun a b h => Fin.castSucc_injective n (he h)) with r | en | ⟨s, en⟩
  · exact .inl r
  · exact step_core9 hn ok he en
  · rcases step_core9 hn ok he en with r | r | ⟨-, r⟩
    · exact .inl (comp s r)
    · exact .inr (.inr ⟨s, r⟩)
    · rw [compl_compl] at r; exact .inr (.inl r)

end N113.Tree
