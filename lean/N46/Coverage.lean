import N46.CovEval
import N46.Score
import RegularCert.Defs

/-!
# The list of windows is complete

`Cov G n T cnt`: every list of `n` different vertices of `G` can be reordered to an entry of the table `T`, unless `G` has a regular induced
subgraph on six vertices. `Cov.step` goes from `n` to `n + 1` by the kernel check `okClasses`.
-/

namespace N46

open Finset RegularCert

variable {V : Type*}

/-- `a` holds the pairs of the vertices `e 0, .., e (N - 1)` of `G`. -/
def HoldsN {N : ℕ} (G : SimpleGraph V) (e : Fin N → V) (a : ℕ) : Prop :=
  ∀ x y : Fin N, x ≠ y → (nbit a (tri x y) = 1 ↔ G.Adj (e x) (e y))

/-! ## Relabelling -/

theorem dg_lt (p s : ℕ) : dg p s < 8 := by
  unfold dg
  change _ &&& (2 ^ 3 - 1) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by norm_num)

theorem tri_tab : ∀ x y : Fin 8, x ≠ y → byteAt triTab (8 * x + y) = tri x y := by decide +kernel

/-- The larger and the smaller vertex of pair number `k`. -/
def hiN (k : ℕ) : ℕ := byteAt hi3 k / 3
def loN (k : ℕ) : ℕ := byteAt lo3 k / 3

theorem hiN_loN : ∀ k < 28, byteAt hi3 k = 3 * hiN k ∧ byteAt lo3 k = 3 * loN k := by decide +kernel
theorem pair_of_tri : ∀ x y : Fin 8, x ≠ y → tri x y < 28 ∧
    ((hiN (tri x y) = x ∧ loN (tri x y) = y) ∨ (hiN (tri x y) = y ∧ loN (tri x y) = x)) := by decide +kernel
theorem tri_lt : ∀ N : Fin 9, ∀ x y : Fin 8, x.val < N.val → y.val < N.val → x ≠ y → tri x y < pairs N := by decide +kernel
theorem tri_comm (i j : ℕ) : tri i j = tri j i := by
  unfold tri
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · rw [if_neg (by omega), if_pos h]
  · rfl
  · rw [if_pos h, if_neg (by omega)]

theorem relabel_sum (a p n : ℕ) : relabel a p n = ∑ k ∈ range n, pairBit a p k * 2 ^ k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [relabel, ih, sum_range_succ, add_comm (∑ _ ∈ _, _)]
    exact congrArg (· + _) (Nat.shiftLeft_eq _ _)

theorem pairBit_eq (a p k : ℕ) :
    pairBit a p k = nbit a (byteAt triTab (8 * dg p (byteAt hi3 k) + dg p (byteAt lo3 k))) := land_shift_one _ _

theorem pairBit_lt (a p k : ℕ) : pairBit a p k < 2 := by rw [pairBit_eq]; exact Nat.lt_succ_of_le (nbit_le _ _)

theorem relabel_lt (a p n : ℕ) : relabel a p n < 2 ^ n := by rw [relabel_sum]; exact digits_lt _ (pairBit_lt a p) n

theorem nbit_relabel (a p : ℕ) {n k : ℕ} (h : k < n) : nbit (relabel a p n) k = pairBit a p k := by
  rw [nbit_eq, relabel_sum]; exact digit_eq _ (pairBit_lt a p) h

theorem nbit_relabel_tri (a p : ℕ) {n : ℕ} {x y : Fin 8} (h : x ≠ y) (hn : tri x y < n) (hd : dg p (3 * x) ≠ dg p (3 * y)) :
    nbit (relabel a p n) (tri x y) = nbit a (tri (dg p (3 * x)) (dg p (3 * y))) := by
  obtain ⟨lt, c⟩ := pair_of_tri x y h
  obtain ⟨h1, h2⟩ := hiN_loN _ lt
  have tt : ∀ i j : ℕ, i < 8 → j < 8 → i ≠ j → byteAt triTab (8 * i + j) = tri i j := fun i j hi hj hij =>
    tri_tab ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hij)
  rw [nbit_relabel a p hn, pairBit_eq, h1, h2]
  rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c1, c2]
  · rw [tt _ _ (dg_lt _ _) (dg_lt _ _) hd]
  · rw [tt _ _ (dg_lt _ _) (dg_lt _ _) hd.symm, tri_comm]

theorem testBit_orBits (p n i : ℕ) : (orBits p n).testBit i = true ↔ ∃ k < n, dg p (3 * k) = i := by
  induction n with
  | zero => simp [orBits]
  | succ n ih =>
    have e : orBits p (n + 1) = 1 <<< dg p (3 * n) ||| orBits p n := rfl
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
theorem order_of_orBits {p N : ℕ} (h : orBits p N = 2 ^ N - 1) :
    ∃ σ : Fin N → Fin N, Function.Injective σ ∧ ∀ i, (σ i).val = dg p (3 * i) := by
  have lt : ∀ i : Fin N, dg p (3 * i) < N := fun i => by
    have := (testBit_orBits p N (dg p (3 * i))).2 ⟨i, i.2, rfl⟩
    rw [h, Nat.testBit_two_pow_sub_one] at this
    simpa using this
  refine ⟨fun i => ⟨_, lt i⟩, Finite.injective_iff_surjective.2 fun j => ?_, fun i => rfl⟩
  obtain ⟨k, hk, e⟩ := (testBit_orBits p N j).1 (by rw [h, Nat.testBit_two_pow_sub_one]; simp)
  exact ⟨⟨k, hk⟩, Fin.ext e⟩

/-! ## Regular graphs on six vertices -/

theorem bitSum_places (c : ℕ) (i : Fin 6) : bitSum c (places i) = ∑ j : Fin 6, if i = j then 0 else nbit c (tri i j) := by
  fin_cases i <;>
    simp (decide := true) only [places, bitSum, land_shift_one, Fin.sum_univ_six, tri, if_true, if_false, Nat.add_eq] <;>
    simp [add_assoc, add_comm, add_left_comm]

theorem okReg_spec {n : ℕ} (h : okReg n = true) : ∀ c < n, nbit regTab c = 1 → degrees c 6 = true := by
  induction n with
  | zero => intro c hc; omega
  | succ n ih =>
    rw [okReg, land_shift_one, Bool.and_eq_true] at h
    intro c hc b
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · exact ih h.2 c hc b
    · have := h.1; rw [b] at this; exact this

theorem degrees_spec {c n : ℕ} (h : degrees c n = true) : ∀ i < n, bitSum c (places i) = bitSum c (places 0) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [degrees, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · exact Nat.eq_of_beq_eq_true h.1

theorem hasReg_of_degrees {G : SimpleGraph V} {e : Fin 6 → V} (he : Function.Injective e) {c : ℕ} (h : HoldsN G e c)
    (d : degrees c 6 = true) : HasReg G 6 := by
  classical
  refine ⟨univ.image e, by rw [card_image_of_injective _ he]; simp, bitSum c (places 0), ?_⟩
  intro v hv
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  rw [← degrees_spec d i i.2, bitSum_places]
  have : ((univ.image e).filter (G.Adj (e i))).card = ∑ j : Fin 6, if G.Adj (e i) (e j) then 1 else 0 := by
    rw [filter_image, card_image_of_injective _ he, card_filter]
  refine Eq.trans ?_ (this.trans (sum_congr rfl fun j _ => ?_))
  · congr
  · by_cases q : i = j
    · subst q; simp
    · rw [if_neg q]
      have := h i j q
      have le := nbit_le c (tri i j)
      split_ifs with r
      · exact (this.2 r).symm
      · have : nbit c (tri i j) ≠ 1 := fun z => r (this.1 z)
        omega

/-! ## One more vertex -/

/-- Entries below `cnt` of `T` hold some order of every list of `n` vertices of `G`, or `G` has a regular six. -/
def Cov (G : SimpleGraph V) (n T cnt : ℕ) : Prop :=
  ∀ e : Fin n → V, Function.Injective e → HasReg G 6 ∨
    ∃ i < cnt, ∃ e' : Fin n → V, Function.Injective e' ∧ (∀ v, (∃ x, e' x = v) ↔ ∃ x, e x = v) ∧
      entryAt T i < 2 ^ pairs n ∧ HoldsN G e' (entryAt T i)

theorem okHint_spec (reg : okReg 32768 = true) {G : SimpleGraph V} {T cnt N c h : ℕ} (hN : N ≤ 8) (ok : okHint T cnt N c h = true)
    {f : Fin N → V} (hf : Function.Injective f) (hc : HoldsN G f c) : HasReg G 6 ∨
    ∃ i < cnt, ∃ e' : Fin N → V, Function.Injective e' ∧ (∀ v, (∃ x, e' x = v) ↔ ∃ x, f x = v) ∧
      entryAt T i < 2 ^ pairs N ∧ HoldsN G e' (entryAt T i) := by
  rw [okHint, force_eq, force_eq, Bool.and_eq_true] at ok
  generalize Nat.shiftRight h 16 = p at ok
  obtain ⟨o, ok⟩ := ok
  obtain ⟨σ, inj, hσ⟩ := order_of_orBits (Nat.eq_of_beq_eq_true o)
  have rel : ∀ (n : ℕ) (x y : Fin N), x ≠ y → tri x y < n →
      (nbit (relabel c p n) (tri x y) = 1 ↔ G.Adj (f (σ x)) (f (σ y))) := fun n x y ne lt => by
    have ne' : σ x ≠ σ y := inj.ne ne
    have := nbit_relabel_tri c p (n := n) (x := ⟨x, by omega⟩) (y := ⟨y, by omega⟩) (by simpa [Fin.ext_iff] using ne) lt
      (by rw [← hσ, ← hσ]; exact fun h => ne' (Fin.ext h))
    rw [show tri x y = tri (⟨x, by omega⟩ : Fin 8) (⟨y, by omega⟩ : Fin 8) from rfl, this, ← hσ, ← hσ]
    exact hc _ _ ne'
  generalize Nat.land h 65535 = i at ok
  cases i with
  | zero =>
    left
    simp only [Bool.and_eq_true] at ok
    have six : 6 ≤ N := Nat.le_of_ble_eq_true ok.1
    have b := Nat.eq_of_beq_eq_true ok.2
    rw [land_shift_one] at b
    have d := okReg_spec reg _ (relabel_lt c p 15) b
    refine hasReg_of_degrees (e := fun j : Fin 6 => f (σ ⟨j, by omega⟩)) (fun a b hab => ?_) (fun x y ne => ?_) d
    · have := inj (hf hab); simpa [Fin.ext_iff] using this
    · exact rel 15 ⟨x, by omega⟩ ⟨y, by omega⟩ (by simpa [Fin.ext_iff] using ne) (tri_spec x y ne).1
  | succ i =>
    right
    simp only [Bool.and_eq_true] at ok
    have b := Nat.eq_of_beq_eq_true ok.2
    refine ⟨i, Nat.le_of_ble_eq_true ok.1, f ∘ σ, hf.comp inj, fun v => ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨x, rfl⟩; exact ⟨σ x, rfl⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨y, rfl⟩ := Finite.injective_iff_surjective.1 inj x
        exact ⟨y, rfl⟩
    · rw [← b]; exact relabel_lt _ _ _
    · rw [← b]
      exact fun x y ne => rel _ x y ne (tri_lt ⟨N, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ x.2 y.2 (by simpa [Fin.ext_iff] using ne))

theorem okExt_spec {T cnt n a H M : ℕ} (h : okExt T cnt n a H M = true) :
    ∀ m < M, ∃ q, okHint T cnt (n + 1) (a + m * 2 ^ pairs n) q = true := by
  induction M with
  | zero => intro m hm; omega
  | succ M ih =>
    rw [okExt, force_eq, Bool.and_eq_true] at h
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact ih h.2 m hm
    · have e : Nat.add a (Nat.shiftLeft m (pairs n)) = a + m * 2 ^ pairs n := congrArg (a + ·) (Nat.shiftLeft_eq _ _)
      rw [e] at h
      exact ⟨_, h.1⟩

/-- What a table of hints shows for the classes `s, .., s + len - 1`. -/
def Settled (T0 T cnt n i : ℕ) : Prop := ∀ m < 2 ^ n, ∃ q, okHint T cnt (n + 1) (entryAt T0 i + m * 2 ^ pairs n) q = true

theorem okClasses_spec {T0 T cnt n : ℕ} {l : List ℕ} {s : ℕ} (h : okClasses T0 T cnt n s l = true) :
    ∀ i, s ≤ i → i < s + l.length → Settled T0 T cnt n i := by
  induction l generalizing s with
  | nil => intro i h1 h2; simp at h2; omega
  | cons H l ih =>
    rw [okClasses, force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact okExt_spec h.1
    · exact ih h.2 i h1 (by simp only [List.length_cons] at h2; omega)

theorem tri_last {n x : ℕ} (h : x < n) : tri n x = pairs n + x := by
  unfold tri; rw [if_pos h]; rfl

theorem Cov.step (reg : okReg 32768 = true) {G : SimpleGraph V} {n T0 c0 T cnt : ℕ} (hn : n + 1 ≤ 8) (cov : Cov G n T0 c0)
    (ok : ∀ i < c0, Settled T0 T cnt n i) : Cov G (n + 1) T cnt := by
  classical
  intro e he
  rcases cov (fun x => e x.castSucc) (fun a b h => Fin.castSucc_injective n (he h)) with r | ⟨i, hi, e', inj', ran, lt, hold⟩
  · exact .inl r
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
  have hm : m < 2 ^ n := digits_lt g hg n
  obtain ⟨q, hq⟩ := ok i hi m hm
  have old : ∀ k < pairs n, nbit (entryAt T0 i + m * 2 ^ pairs n) k = nbit (entryAt T0 i) k := fun k hk => by
    unfold nbit; rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ lt, if_pos hk]
  have nw : ∀ x : Fin n, nbit (entryAt T0 i + m * 2 ^ pairs n) (tri n x) = 1 ↔ G.Adj v (e' x) := fun x => by
    have : nbit (entryAt T0 i + m * 2 ^ pairs n) (tri n x) = nbit m x := by
      unfold nbit
      rw [add_comm, mul_comm, tri_last x.2, Nat.testBit_two_pow_mul_add _ lt, if_neg (by omega), Nat.add_sub_cancel_left]
    rw [this, nbit_eq, digit_eq g hg x.2]
    simp [g]
  have hold' : HoldsN G f (entryAt T0 i + m * 2 ^ pairs n) := by
    intro a b
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
    · intro h; exact absurd rfl h
    · intro _; rw [fc, fl]; exact nw b
    · intro _; rw [fc, fl, tri_comm, G.adj_comm]; exact nw a
    · intro h
      have ne : a ≠ b := fun z => h (congrArg _ z)
      have t : tri a b < pairs n :=
        tri_lt ⟨n, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ a.2 b.2 (by simpa [Fin.ext_iff] using ne)
      rw [fc, fc]
      exact (iff_of_eq (congrArg (· = 1) (old _ t))).trans (hold a b ne)
  rcases okHint_spec reg hn hq hf hold' with r | ⟨j, hj, e2, h1, h2, h3, h4⟩
  · exact .inl r
  refine .inr ⟨j, hj, e2, h1, fun w => (h2 w).trans ?_, h3, h4⟩
  constructor
  · rintro ⟨x, rfl⟩
    refine Fin.lastCases ⟨Fin.last n, fl.symm⟩ (fun x => ?_) x
    obtain ⟨y, hy⟩ := (ran (e' x)).1 ⟨x, rfl⟩
    exact ⟨y.castSucc, by rw [fc]; exact hy⟩
  · rintro ⟨x, rfl⟩
    refine Fin.lastCases ⟨Fin.last n, fl⟩ (fun x => ?_) x
    obtain ⟨y, hy⟩ := (ran (e x.castSucc)).2 ⟨x, rfl⟩
    exact ⟨y.castSucc, by rw [fc]; exact hy⟩

theorem Cov.one (G : SimpleGraph V) : Cov G 1 cls1 1 := fun e he =>
  .inr ⟨0, by norm_num, e, he, fun _ => Iff.rfl, by decide +kernel, fun x y h => absurd (Subsingleton.elim x y) h⟩

/-- The theorem from its kernel checks. -/
theorem main_of_checks (inv : Inv) (reg : okReg 32768 = true)
    (cov7 : ∀ (V : Type) (G : SimpleGraph V), Cov G 7 cls7 964) (last : ∀ i < 964, Settled cls7 winTab numWin 7 i)
    (win : ∀ i < numWin, check (win i) = true) (G : SimpleGraph (Fin 46)) : HasReg G 6 := by
  by_contra no
  obtain ⟨U, hU, pos⟩ := exists_score_nonneg (V := Fin 46) (by simp) (F G)
  let e : Fin 8 → Fin 46 := fun i => U.orderEmbOfFin hU i
  have ran : ∀ v, (∃ x, e x = v) ↔ v ∈ U := fun v => by
    have := U.range_orderEmbOfFin hU
    rw [← mem_coe, ← this]; rfl
  rcases (cov7 _ G).step reg (by norm_num) last e (U.orderEmbOfFin hU).injective with r | ⟨i, hi, e', inj, h1, -, h2⟩
  · exact no r
  have img : univ.image e' = U := by
    ext v; rw [← ran v, ← h1 v]; simp
  have := score_neg inv G inj h2 (win i hi)
  rw [img] at this
  exact absurd pos (not_le.2 this)

end N46
