import N113.CovEval
import N46.Coverage

/-!
# The two lists of windows are complete

`Cov allow sym G n T cnt`: every list of `n` different vertices of `G` can be reordered to an entry of the table `T` (or, with `sym`, to the complement
of one), unless `G` has a regular induced subgraph that counts (`Bad`). `Cov.step` goes from `n` to `n + 1` by the kernel check `okClasses`.
-/

namespace N113

open Finset RegularCert
open N46 (HoldsN nbit tri pairs relabel relabel_lt entryAt orBits force force_eq land_shift_one byteAt triTab nbit_le tri_lt tri_tab)

variable {V : Type*} {allow : ℕ → ℕ → Bool} {sym : Bool}

open scoped Classical in
/-- A regular induced subgraph that counts. -/
def Bad (allow : ℕ → ℕ → Bool) (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, ∃ d, allow S.card d = true ∧ ∀ v ∈ S, (S.filter (G.Adj v)).card = d

/-- `allow` does not change under complements. -/
def Sym (allow : ℕ → ℕ → Bool) : Prop := ∀ (V : Type) (G : SimpleGraph V), Bad allow Gᶜ → Bad allow G

theorem regAll_spec {c m d n : ℕ} (h : regAll c m d n = true) : ∀ i < n, rowSum c i m = d := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [regAll, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · exact Nat.eq_of_beq_eq_true h.1

theorem rowSum_eq (c i n : ℕ) (hi : i < 8) (hn : n ≤ 8) :
    rowSum c i n = ∑ j ∈ range n, if i = j then 0 else nbit c (tri i j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih (by omega), rowSum, add_comm (rowSum c i n)]
    refine congrArg (· + rowSum c i n) ?_
    by_cases e : i = n
    · subst e; simp
    · have b : Nat.beq i n = false := Bool.eq_false_iff.2 fun h => e (Nat.eq_of_beq_eq_true h)
      rw [b, if_neg e, cond_false, land_shift_one]
      exact congrArg (nbit c) (tri_tab ⟨i, hi⟩ ⟨n, by omega⟩ (by simpa using e))

theorem bad_of_okReg {G : SimpleGraph V} {N r m : ℕ} (hN : N ≤ 8) {f : Fin N → V} (hf : Function.Injective f) (hr : HoldsN G f r)
    (h : okReg allow N r m = true) : Bad allow G := by
  classical
  rw [okReg, force_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨le, al, reg⟩ := h
  have le : m ≤ N := Nat.le_of_ble_eq_true le
  let e : Fin m → V := fun j => f ⟨j, by omega⟩
  have he : Function.Injective e := fun a b hab => by simpa [Fin.ext_iff] using hf hab
  refine ⟨univ.image e, rowSum r 0 m, by rw [card_image_of_injective _ he]; simpa using al, ?_⟩
  intro v hv
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  rw [← regAll_spec reg i i.2, rowSum_eq r i m (by omega) (by omega), Finset.sum_range fun j => if (i : ℕ) = j then 0 else nbit r (tri i j)]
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

/-- Some order of the vertices of `e` is entry `i` of `T`. -/
def Entry (G : SimpleGraph V) (T cnt : ℕ) {n : ℕ} (e : Fin n → V) : Prop :=
  ∃ i < cnt, ∃ e' : Fin n → V, Function.Injective e' ∧ (∀ v, (∃ x, e' x = v) ↔ ∃ x, e x = v) ∧
    entryAt T i < 2 ^ pairs n ∧ HoldsN G e' (entryAt T i)

def Cov (allow : ℕ → ℕ → Bool) (sym : Bool) (G : SimpleGraph V) (n T cnt : ℕ) : Prop :=
  ∀ e : Fin n → V, Function.Injective e → Bad allow G ∨ Entry G T cnt e ∨ (sym = true ∧ Entry Gᶜ T cnt e)

theorem holds_compl {G : SimpleGraph V} {N r t : ℕ} (hN : N ≤ 8) {f : Fin N → V} (hf : Function.Injective f) (hr : HoldsN G f r)
    (lt : r < 2 ^ pairs N) (h : r + t = 2 ^ pairs N - 1) : HoldsN Gᶜ f t := by
  intro x y ne
  have k : tri x y < pairs N :=
    tri_lt ⟨N, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ x.2 y.2 (by simpa [Fin.ext_iff] using ne)
  have e : t = 2 ^ pairs N - (r + 1) := by omega
  have b : nbit t (tri x y) = 1 ↔ ¬ nbit r (tri x y) = 1 := by
    unfold nbit
    rw [e, Nat.testBit_two_pow_sub_succ lt]
    cases r.testBit (tri x y) <;> simp [k]
  rw [b, hr x y ne, SimpleGraph.compl_adj]
  exact ⟨fun h => ⟨fun z => ne (hf z), h⟩, fun h => h.2⟩

theorem okHint_spec {G : SimpleGraph V} {T cnt N c h : ℕ} (hN : N ≤ 8) (ok : okHint allow sym T cnt N c h = true)
    {f : Fin N → V} (hf : Function.Injective f) (hc : HoldsN G f c) :
    Bad allow G ∨ Entry G T cnt f ∨ (sym = true ∧ Entry Gᶜ T cnt f) := by
  rw [okHint, force_eq, force_eq, Bool.and_eq_true, force_eq] at ok
  generalize Nat.shiftRight h 16 = p at ok
  obtain ⟨o, ok⟩ := ok
  obtain ⟨σ, inj, hσ⟩ := N46.order_of_orBits (Nat.eq_of_beq_eq_true o)
  have lt := relabel_lt c p (pairs N)
  have hr : HoldsN G (f ∘ σ) (relabel c p (pairs N)) := fun x y ne => by
    have ne' : σ x ≠ σ y := inj.ne ne
    have k : tri x y < pairs N :=
      tri_lt ⟨N, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ x.2 y.2 (by simpa [Fin.ext_iff] using ne)
    have := N46.nbit_relabel_tri c p (n := pairs N) (x := ⟨x, by omega⟩) (y := ⟨y, by omega⟩) (by simpa [Fin.ext_iff] using ne) k
      (by rw [← hσ, ← hσ]; exact fun h => ne' (Fin.ext h))
    rw [show tri x y = tri (⟨x, by omega⟩ : Fin 8) (⟨y, by omega⟩ : Fin 8) from rfl, this, ← hσ, ← hσ]
    exact hc _ _ ne'
  have ran : ∀ v, (∃ x, (f ∘ σ) x = v) ↔ ∃ x, f x = v := fun v => by
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨σ x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := Finite.injective_iff_surjective.1 inj x
      exact ⟨y, rfl⟩
  generalize relabel c p (pairs N) = r at ok lt hr
  generalize Nat.land h 32767 = i at ok
  generalize Nat.land (Nat.shiftRight h 15) 1 = flip at ok
  cases q : Nat.ble 32752 i with
  | true => rw [q, cond_true] at ok; exact .inl (bad_of_okReg hN (hf.comp inj) hr ok)
  | false =>
    right
    rw [q, cond_false, okEntry, Bool.and_eq_true] at ok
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
        holds_compl hN (hf.comp inj) hr lt (Nat.eq_of_beq_eq_true ok.2.2)⟩

theorem okExt_spec {T cnt n a H M : ℕ} (h : okExt allow sym T cnt n a H M = true) :
    ∀ m < M, ∃ q, okHint allow sym T cnt (n + 1) (a + m * 2 ^ pairs n) q = true := by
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

def Settled (allow : ℕ → ℕ → Bool) (sym : Bool) (T0 T cnt n i : ℕ) : Prop :=
  ∀ m < 2 ^ n, ∃ q, okHint allow sym T cnt (n + 1) (entryAt T0 i + m * 2 ^ pairs n) q = true

theorem okClasses_spec {T0 T cnt n : ℕ} {l : List ℕ} {s : ℕ} (h : okClasses allow sym T0 T cnt n s l = true) :
    ∀ i, s ≤ i → i < s + l.length → Settled allow sym T0 T cnt n i := by
  induction l generalizing s with
  | nil => intro i h1 h2; simp at h2; omega
  | cons H l ih =>
    rw [okClasses, force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact okExt_spec h.1
    · exact ih h.2 i h1 (by simp only [List.length_cons] at h2; omega)

/-- One more vertex, for a list whose first `n` vertices are an entry of the table. -/
theorem step_core {G : SimpleGraph V} {n T0 c0 T cnt : ℕ} (hn : n + 1 ≤ 8) (ok : ∀ i < c0, Settled allow sym T0 T cnt n i)
    {e : Fin (n + 1) → V} (he : Function.Injective e) (en : Entry G T0 c0 fun x : Fin n => e x.castSucc) :
    Bad allow G ∨ Entry G T cnt e ∨ (sym = true ∧ Entry Gᶜ T cnt e) := by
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
        tri_lt ⟨n, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ a.2 b.2 (by simpa [Fin.ext_iff] using ne)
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
  have move : ∀ G' : SimpleGraph V, Entry G' T cnt f → Entry G' T cnt e := fun G' ⟨j, hj, e2, h1, h2, h3, h4⟩ =>
    ⟨j, hj, e2, h1, fun w => (h2 w).trans (same w), h3, h4⟩
  rcases okHint_spec hn hq hf hold' with r | r | ⟨s, r⟩
  · exact .inl r
  · exact .inr (.inl (move _ r))
  · exact .inr (.inr ⟨s, move _ r⟩)

theorem Cov.step {G : SimpleGraph V} (comp : sym = true → Bad allow Gᶜ → Bad allow G) {n T0 c0 T cnt : ℕ} (hn : n + 1 ≤ 8)
    (cov : Cov allow sym G n T0 c0) (ok : ∀ i < c0, Settled allow sym T0 T cnt n i) : Cov allow sym G (n + 1) T cnt := by
  intro e he
  rcases cov (fun x => e x.castSucc) (fun a b h => Fin.castSucc_injective n (he h)) with r | en | ⟨s, en⟩
  · exact .inl r
  · exact step_core hn ok he en
  · rcases step_core hn ok he en with r | r | ⟨-, r⟩
    · exact .inl (comp s r)
    · exact .inr (.inr ⟨s, r⟩)
    · rw [compl_compl] at r; exact .inr (.inl r)

theorem Cov.one (G : SimpleGraph V) {T : ℕ} (h : entryAt T 0 < 2 ^ pairs 1) : Cov allow sym G 1 T 1 := fun e he =>
  .inr (.inl ⟨0, by norm_num, e, he, fun _ => Iff.rfl, h, fun x y h => absurd (Subsingleton.elim x y) h⟩)

/-! ## What `Bad` means for the two lists -/

theorem bad_main {G : SimpleGraph V} (h : Bad allowMain G) : HasRegGE G 7 := by
  obtain ⟨S, d, a, r⟩ := h
  exact ⟨S, Nat.le_of_ble_eq_true a, d, fun v hv => by convert r v hv⟩

theorem bad_main_compl {G : SimpleGraph V} (h : Bad allowMain Gᶜ) : Bad allowMain G := by
  obtain ⟨S, c, r⟩ := bad_main h
  have := RegularOn.compl r
  rw [compl_compl] at this
  obtain ⟨d, hd⟩ := this
  exact ⟨S, d, Nat.ble_eq_true_of_le c, fun v hv => by convert hd v hv⟩

end N113
