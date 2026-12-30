import N113.TreeCov

/-!
# Coverage by decision trees with an unavoidable set

As `TreeCov.lean`, with one more way to close a branch: the graph contains an entry of a second table `U` (`u` graphs on `k` vertices). So a table `T` has to hold only the graphs without
a regular set that counts and without an entry of `U`; when it is empty, `U` is unavoidable.
-/

namespace N113.Tree

open Finset RegularCert
open N46 (HoldsN nbit nbit_eq nbit_le tri pairs byteAt force force_eq)

/-- A hint: as `okHint9` (without complements); the numbers `64000 + j` say that the first `k` vertices of the relabelled graph are entry `j` of `U`. -/
def okHintU (allow : Nat → Nat → Bool) (U u k T cnt N c h : Nat) : Bool :=
  force (Nat.land h 65535) fun i => force (Nat.shiftRight h 17) fun p => Nat.beq (orBits9 p N) (Nat.sub (Nat.pow 2 N) 1) &&
    force (relabel9 c p (pairs N)) fun r =>
      bif Nat.ble 65520 i then okReg9 allow N r (Nat.sub i 65520) else
      bif Nat.ble 64000 i then Nat.blt (Nat.sub i 64000) u && (Nat.ble k N && Nat.beq (Nat.mod r (Nat.pow 2 (pairs k))) (entry9 U (Nat.sub i 64000))) else
      Nat.blt i cnt && Nat.beq r (entry9 T i)

def okTU (allow : Nat → Nat → Bool) (U u kk T cnt n a : Nat) : Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, P, H, cont => force (Nat.add a (Nat.shiftLeft P (pairs n))) (fun c => okHintU allow U u kk T cnt (Nat.succ n) c (Nat.shiftRight (Nat.land H 1208925819614629174706175) 4)) &&
      force (Nat.shiftRight H 80) cont
  | j+1, k, P, H, cont => bif Nat.beq (Nat.land H 15) k then
        force (Nat.add (Nat.mod a (Nat.pow 2 (pairs k))) (Nat.shiftLeft P (pairs k))) (fun c =>
          okHintU allow U u kk T 0 (Nat.succ k) c (Nat.shiftRight (Nat.land H 1208925819614629174706175) 4)) && force (Nat.shiftRight H 80) cont
      else okTU allow U u kk T cnt n a j (Nat.succ k) P H (fun H' => force (Nat.add P (Nat.pow 2 k)) (fun P' => okTU allow U u kk T cnt n a j (Nat.succ k) P' H' cont))

def okClassesU (allow : Nat → Nat → Bool) (U u k T0 T cnt n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | s, H :: l => force (entry9 T0 s) (fun a => okTU allow U u k T cnt n a n 0 0 H (fun _ => true)) && okClassesU allow U u k T0 T cnt n (Nat.succ s) l

variable {V : Type*} {allow : ℕ → ℕ → Bool} {U u k : ℕ}

/-- `G` contains one of the `u` graphs of `U`, on `k` vertices. -/
def Hit (G : SimpleGraph V) (U u k : ℕ) : Prop := ∃ j < u, ∃ f : Fin k → V, Function.Injective f ∧ HoldsN G f (entry9 U j)

theorem okHintU_spec {G : SimpleGraph V} {T cnt N c h : ℕ} (hN : N ≤ 13) (ok : okHintU allow U u k T cnt N c h = true)
    {f : Fin N → V} (hf : Function.Injective f) (hc : HoldsN G f c) : Bad allow G ∨ Hit G U u k ∨ Entry9 G T cnt f := by
  rw [okHintU, force_eq, force_eq, Bool.and_eq_true, force_eq] at ok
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
  cases q : Nat.ble 65520 i with
  | true => rw [q, cond_true] at ok; exact .inl (bad_of_okReg9 hN (hf.comp inj) hr ok)
  | false =>
    right
    rw [q, cond_false] at ok
    cases q2 : Nat.ble 64000 i with
    | true =>
      rw [q2, cond_true, Bool.and_eq_true, Bool.and_eq_true] at ok
      have hk : k ≤ N := Nat.le_of_ble_eq_true ok.2.1
      have e : r % 2 ^ pairs k = entry9 U (Nat.sub i 64000) := Nat.eq_of_beq_eq_true ok.2.2
      refine .inl ⟨_, Nat.le_of_ble_eq_true ok.1, (f ∘ σ) ∘ Fin.castLE hk, (hf.comp inj).comp (Fin.castLE_injective hk), fun x y ne => ?_⟩
      have t : tri x y < pairs k :=
        tri_lt9 ⟨k, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ x.2 y.2 (by simpa [Fin.ext_iff] using ne)
      have z : nbit (r % 2 ^ pairs k) (tri x y) = nbit r (tri x y) := by
        unfold nbit; rw [Nat.testBit_mod_two_pow]; simp [t]
      rw [← e, z]
      exact hr (Fin.castLE hk x) (Fin.castLE hk y) ((Fin.castLE_injective hk).ne ne)
    | false =>
      rw [q2, cond_false, Bool.and_eq_true] at ok
      have b := Nat.eq_of_beq_eq_true ok.2
      exact .inr ⟨i, Nat.le_of_ble_eq_true ok.1, f ∘ σ, hf.comp inj, ran, b ▸ lt, b ▸ hr⟩

def GoodU (allow : ℕ → ℕ → Bool) (U u kk T cnt n a m : ℕ) : Prop :=
  (∃ q, okHintU allow U u kk T cnt (n + 1) (a + m * 2 ^ pairs n) q = true) ∨
    ∃ k < n, ∃ q, okHintU allow U u kk T 0 (k + 1) (a % 2 ^ pairs k + m % 2 ^ k * 2 ^ pairs k) q = true

theorem okTU_spec {kk T cnt n a : ℕ} : ∀ (j k P H : ℕ) (cont : ℕ → Bool), k + j = n → okTU allow U u kk T cnt n a j k P H cont = true →
    (∀ m < 2 ^ n, m % 2 ^ k = P → GoodU allow U u kk T cnt n a m) ∧ ∃ H', cont H' = true := by
  intro j
  induction j with
  | zero =>
    intro k P H cont hk h
    rw [okTU, Bool.and_eq_true, force_eq, force_eq] at h
    refine ⟨fun m hm hP => .inl ⟨Nat.shiftRight (Nat.land H 1208925819614629174706175) 4, ?_⟩, _, h.2⟩
    · have e : Nat.add a (Nat.shiftLeft P (pairs n)) = a + m * 2 ^ pairs n := by
        obtain rfl : k = n := by omega
        rw [← hP, Nat.mod_eq_of_lt hm]
        exact congrArg (a + ·) (Nat.shiftLeft_eq _ _)
      rw [← e]; exact h.1
  | succ j ih =>
    intro k P H cont hk h
    rw [okTU] at h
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

def SettledU (allow : ℕ → ℕ → Bool) (U u k T0 T cnt n i : ℕ) : Prop := ∀ m < 2 ^ n, GoodU allow U u k T cnt n (entry9 T0 i) m

theorem okClassesU_spec {T0 T cnt n : ℕ} {l : List ℕ} {s : ℕ} (h : okClassesU allow U u k T0 T cnt n s l = true) :
    ∀ i, s ≤ i → i < s + l.length → SettledU allow U u k T0 T cnt n i := by
  induction l generalizing s with
  | nil => intro i h1 h2; simp at h2; omega
  | cons H l ih =>
    rw [okClassesU, force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact fun m hm => (okTU_spec n 0 0 H _ (by omega) h.1).1 m hm (by simp [Nat.mod_one])
    · exact ih h.2 i h1 (by simp only [List.length_cons] at h2; omega)

def CovU (allow : ℕ → ℕ → Bool) (U u k : ℕ) (G : SimpleGraph V) (n T cnt : ℕ) : Prop :=
  ∀ e : Fin n → V, Function.Injective e → Bad allow G ∨ Hit G U u k ∨ Entry9 G T cnt e

theorem CovU.one (G : SimpleGraph V) {T : ℕ} (h : entry9 T 0 < 2 ^ pairs 1) : CovU allow U u k G 1 T 1 := fun e he =>
  .inr (.inr ⟨0, by norm_num, e, he, fun _ => Iff.rfl, h, fun x y h => absurd (Subsingleton.elim x y) h⟩)

theorem stepU {G : SimpleGraph V} {n T0 c0 T cnt : ℕ} (hn : n + 1 ≤ 13)
    (cov : CovU allow U u k G n T0 c0) (ok : ∀ i < c0, SettledU allow U u k T0 T cnt n i) : CovU allow U u k G (n + 1) T cnt := by
  classical
  intro e he
  rcases cov (fun x => e x.castSucc) (fun a b h => Fin.castSucc_injective n (he h)) with r | r | en
  · exact .inl r
  · exact .inr (.inl r)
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
    exact (okHintU_spec hn hq (snoc_injective inj' new) (holds_snoc (by omega) lt hold nb)).imp_right
      (Or.imp_right fun ⟨j, hj, e2, h1, h2, h3, h4⟩ => ⟨j, hj, e2, h1, fun w => (h2 w).trans (same w), h3, h4⟩)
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
    rcases okHintU_spec (by omega) hq (snoc_injective (inj'.comp hc) (fun x => new (c x)))
      (holds_snoc (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _)) hold' nb') with r | r | ⟨j, hj, -⟩
    · exact .inl r
    · exact .inr (.inl r)
    · exact absurd hj (Nat.not_lt_zero j)

end N113.Tree

#print axioms N113.Tree.stepU
