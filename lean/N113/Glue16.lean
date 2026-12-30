import GlueTab16
import N113.TreeHit
import N113.SmallLogic
import N113.SmallUp

/-!
# N_{≥6}(4,5) ≤ 16: gluing at a vertex of largest degree

`v` has the largest degree `D`. Its neighbours are one of the listed (3,5) graphs `A` on `D` vertices, its non-neighbours contain a member `B` of an unavoidable set of (4,4) graphs.
`Case D A k B` says that no graph on 16 vertices has these two parts, no vertex of more than `D` neighbours and none of the excluded sets; each is proved from a refutation (`Rup16.Ref16`).
-/

namespace N113.Glue16

open Finset RegularCert Tree
open N46 (HoldsN nbit nbit_le tri pairs tri_comm)

/-- The excluded sets, for a graph `adj` on `0, .., 15` with at most `D` neighbours at every vertex. -/
def Clean (adj : ℕ → ℕ → Bool) (D : ℕ) : Prop := Rup16.Avoid Rup16.four 16 (D + 1) adj

/-- Vertex 15 is adjacent to `0, .., D - 1`, which form `A`, and not to the others, the first `k` of which form `B`. -/
def Parts (adj : ℕ → ℕ → Bool) (D A k B : ℕ) : Prop :=
  (∀ a < D, adj a 15 = true) ∧ (∀ a, D ≤ a → a < 15 → adj a 15 = false) ∧ (∀ a b, a < b → b < D → adj a b = A.testBit (b * (b - 1) / 2 + a)) ∧
    ∀ a b, D ≤ a → a < b → b < D + k → adj a b = B.testBit ((b - D) * (b - D - 1) / 2 + (a - D))

def Case (D A k B : ℕ) : Prop := ∀ adj, Clean adj D → Parts adj D A k B → False

/-- What is known about the pair `a < b`; `s`: the pairs (0, D) and (1, D) are given too. -/
def known (D A k B : ℕ) (s : Option (Bool × Bool)) (a b : ℕ) : Option Bool :=
  if b = 15 then some (decide (a < D)) else if b < D then some (A.testBit (b * (b - 1) / 2 + a)) else
  if D ≤ a ∧ b < D + k then some (B.testBit ((b - D) * (b - D - 1) / 2 + (a - D))) else
  match s with
  | none => none
  | some (p, q) => if b = D ∧ a = 0 then some p else if b = D ∧ a = 1 then some q else none

def ok (D A k B : ℕ) (s : Option (Bool × Bool)) (es ns : List ℕ) : Bool :=
  es.all (fun x => decide (x &&& 31 < x >>> 5 ∧ x >>> 5 ≤ 15) && known D A k B s (x &&& 31) (x >>> 5) == some true) &&
  ns.all (fun x => decide (x &&& 31 < x >>> 5 ∧ x >>> 5 ≤ 15) && known D A k B s (x &&& 31) (x >>> 5) == some false)

theorem known_spec {adj : ℕ → ℕ → Bool} {D A k B a b : ℕ} {s : Option (Bool × Bool)} {c : Bool} (hp : Parts adj D A k B)
    (hs : ∀ p q, s = some (p, q) → adj 0 D = p ∧ adj 1 D = q) (h : a < b ∧ b ≤ 15) (e : known D A k B s a b = some c) : adj a b = c := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have e1 : ∀ z : Bool, (z = decide (a < D)) → adj a 15 = z ∨ ¬ a < 15 := fun z hz => by
    by_cases y : a < 15
    · left; by_cases x : a < D
      · rw [h1 a x, hz]; simp [x]
      · rw [h2 a (by omega) y, hz]; simp [x]
    · exact .inr y
  rcases s with _ | ⟨p, q⟩ <;> unfold known at e <;> dsimp only at e <;> split_ifs at e with c1 c2 c3 d1 d2
  any_goals first
    | (subst c1; exact (e1 c (Option.some.inj e).symm).resolve_right (by omega))
    | (rw [h3 a b h.1 c2]; exact Option.some.inj e)
    | (rw [h4 a b c3.1 h.1 c3.2]; exact Option.some.inj e)
  · rw [d1.1, d1.2, (hs p q rfl).1]; exact Option.some.inj e
  · rw [d2.1, d2.2, (hs p q rfl).2]; exact Option.some.inj e

theorem of_ref {D A k B d : ℕ} {s : Option (Bool × Bool)} {es ns : List ℕ} (h : Rup16.Ref16 d es ns) (hd : d = D + 1) (o : ok D A k B s es ns = true) :
    ∀ adj, Clean adj D → Parts adj D A k B → (∀ p q, s = some (p, q) → adj 0 D = p ∧ adj 1 D = q) → False := by
  subst hd
  intro adj av hp hs
  rw [ok, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at o
  refine h adj av (fun x hx => ?_) (fun x hx => ?_)
  · have := o.1 x hx
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact known_spec hp hs this.1 this.2
  · have := o.2 x hx
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact known_spec hp hs this.1 this.2

theorem case_of {D A k B d : ℕ} {es ns : List ℕ} (h : Rup16.Ref16 d es ns) (hd : d = D + 1) (o : ok D A k B none es ns = true) : Case D A k B :=
  fun adj c p => of_ref h hd o adj c p (fun _ _ h => by cases h)

/-- A case in four parts. -/
theorem case_split {D A k B d : ℕ} {e0 n0 e1 n1 e2 n2 e3 n3 : List ℕ} (hd : d = D + 1) (h0 : Rup16.Ref16 d e0 n0) (h1 : Rup16.Ref16 d e1 n1) (h2 : Rup16.Ref16 d e2 n2) (h3 : Rup16.Ref16 d e3 n3)
    (o0 : ok D A k B (some (false, false)) e0 n0 = true) (o1 : ok D A k B (some (false, true)) e1 n1 = true) (o2 : ok D A k B (some (true, false)) e2 n2 = true)
    (o3 : ok D A k B (some (true, true)) e3 n3 = true) : Case D A k B := by
  intro adj c p
  cases x : adj 0 D <;> cases y : adj 1 D
  · exact of_ref h0 hd o0 adj c p (fun _ _ h => by cases h; exact ⟨x, y⟩)
  · exact of_ref h1 hd o1 adj c p (fun _ _ h => by cases h; exact ⟨x, y⟩)
  · exact of_ref h2 hd o2 adj c p (fun _ _ h => by cases h; exact ⟨x, y⟩)
  · exact of_ref h3 hd o3 adj c p (fun _ _ h => by cases h; exact ⟨x, y⟩)

/-! ## From a pattern to a regular set -/

/-- Adjacency in the pattern `p`. -/
def Q (p m : ℕ) (a b : Fin m) : Bool := if a < b then Rup16.pbit p a b == 1 else if b < a then Rup16.pbit p b a == 1 else false

theorem rdeg_eq (p m : ℕ) (a : Fin m) : (univ.filter fun b => Q p m a b = true).card = Rup16.rdeg p a m := by
  let f : ℕ → ℕ := fun u => if u < a.val then Rup16.pbit p u a else if a.val < u then Rup16.pbit p a u else 0
  have h : ∀ j, Rup16.rdeg p a j = ∑ u ∈ range j, f u := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [sum_range_succ, ← ih]
      show Rup16.rdeg p a j + _ = _
      congr 1
      show Bool.rec (Bool.rec 0 (Rup16.pbit p a j) (Nat.blt a j)) (Rup16.pbit p j a) (Nat.blt j a) = f j
      by_cases h1 : j < a.val
      · rw [show Nat.blt j a = true from Nat.ble_eq_true_of_le h1]; simp only [f, if_pos h1]
      · rw [show Nat.blt j a = false from by cases h' : Nat.blt j a; rfl; exact absurd (Nat.le_of_ble_eq_true h') h1]
        by_cases h2 : a.val < j
        · rw [show Nat.blt a j = true from Nat.ble_eq_true_of_le h2]; simp only [f, if_neg h1, if_pos h2]
        · rw [show Nat.blt a j = false from by cases h' : Nat.blt a j; rfl; exact absurd (Nat.le_of_ble_eq_true h') h2]; simp only [f, if_neg h1, if_neg h2]
  rw [h, card_filter, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun b _ => ?_
  have l1 := Rup16.pbit_lt p a b
  have l2 := Rup16.pbit_lt p b a
  simp only [f, Q, Fin.lt_def]
  rcases Nat.lt_trichotomy a.val b.val with h1 | h1 | h1
  · simp only [if_pos h1, if_neg (show ¬ b.val < a.val by omega), beq_iff_eq]; split_ifs <;> omega
  · simp only [if_neg (show ¬ a.val < b.val by omega), if_neg (show ¬ b.val < a.val by omega)]; simp
  · simp only [if_pos h1, if_neg (show ¬ a.val < b.val by omega), beq_iff_eq]; split_ifs <;> omega

theorem regular {p m : ℕ} (h : Rup16.isReg p m = true) (a : Fin m) : (univ.filter fun b => Q p m a b = true).card = Rup16.rdeg p 0 m := by
  rw [rdeg_eq, Rup16.isReg_spec h a a.2]

theorem reg4 : ∀ a : Fin 4, (univ.filter fun b => Q Rup16.four 4 a b = true).card = 3 := by decide +kernel
theorem reg5 : ∀ a : Fin 5, (univ.filter fun b => Q 0 5 a b = true).card = 0 := by decide +kernel

variable {V : Type*}

open scoped Classical in
theorem set_of_occurs {G : SimpleGraph V} {adj : ℕ → ℕ → Bool} {n m p d : ℕ} {σ : ℕ → V} (inj : ∀ a < n, ∀ b < n, σ a = σ b → a = b)
    (ha : ∀ a < n, ∀ b < n, (adj a b = true ↔ G.Adj (σ a) (σ b))) (h : Rup16.Occurs adj n m p) (hd : ∀ a : Fin m, (univ.filter fun b => Q p m a b = true).card = d) :
    ∃ S : Finset V, S.card = m ∧ ∀ v ∈ S, (S.filter (G.Adj v)).card = d := by
  obtain ⟨s, mono, lt, hs⟩ := h
  let t : Fin m → V := fun a => σ (s a)
  have ti : Function.Injective t := by
    intro a b hab
    have e := inj _ (lt a a.2) _ (lt b b.2) hab
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · exact absurd e (mono a b h b.2).ne
    · exact Fin.ext h
    · exact absurd e (mono b a h a.2).ne'
  have key : ∀ a b : Fin m, Q p m a b = true ↔ G.Adj (t a) (t b) := by
    intro a b
    unfold Q
    split_ifs with h1 h2
    · rw [beq_iff_eq, ← hs a b h1 b.2, ha _ (lt a a.2) _ (lt b b.2)]
    · rw [beq_iff_eq, ← hs b a h2 a.2, ha _ (lt b b.2) _ (lt a a.2), G.adj_comm]
    · have : a = b := by apply Fin.ext; have h1 : ¬ a.val < b.val := h1; have h2 : ¬ b.val < a.val := h2; omega
      subst this; simp
  refine ⟨univ.map ⟨t, ti⟩, by simp, fun v hv => ?_⟩
  obtain ⟨a, -, rfl⟩ := mem_map.1 hv
  rw [filter_map, card_map, ← hd a]
  congr 1
  ext b
  simp only [mem_filter, mem_univ, true_and, Function.comp]
  exact (key a b).symm

/-! ## The gluing -/

/-- The three excluded things, in a graph on 16 vertices. -/
structure Free (G : SimpleGraph (Fin 16)) : Prop where
  clique : G.CliqueFree 4
  indep : G.IndepSetFree 5
  reg : ¬ HasRegGE G 6

open scoped Classical in
theorem core {G : SimpleGraph (Fin 16)} (hG : Free G) {v : Fin 16} {D k A B : ℕ} (dv : (univ.filter (G.Adj v)).card = D) (mx : ∀ w, (univ.filter (G.Adj w)).card ≤ D) (hk : D + k ≤ 15)
    {f : Fin D → Fin 16} (fi : Function.Injective f) (fv : ∀ x, G.Adj v (f x)) (fA : HoldsN G f A)
    {g : Fin k → Fin 16} (gi : Function.Injective g) (gv : ∀ x, ¬ G.Adj v (g x) ∧ g x ≠ v) (gB : HoldsN G g B) (hc : Case D A k B) : False := by
  let s0 : Fin 16 → Fin 16 := fun a => if h : a.val < D then f ⟨a, h⟩ else if h2 : a.val - D < k then g ⟨a - D, h2⟩ else v
  have s0f : ∀ a : Fin 16, ∀ h : a.val < D, s0 a = f ⟨a, h⟩ := fun a h => by simp only [s0, dif_pos h]
  have s0g : ∀ a : Fin 16, ¬ a.val < D → ∀ h2 : a.val - D < k, s0 a = g ⟨a - D, h2⟩ := fun a h h2 => by simp only [s0, dif_neg h, dif_pos h2]
  have s0v : ∀ a : Fin 16, a.val = 15 → s0 a = v := fun a h => by simp only [s0]; rw [dif_neg (by omega), dif_neg (by omega)]
  let S : Finset (Fin 16) := univ.filter fun a => a.val < D + k ∨ a.val = 15
  have hinj : Set.InjOn s0 (S : Set (Fin 16)) := by
    intro a ha b hb hab
    have ha : a.val < D + k ∨ a.val = 15 := (mem_filter.1 (mem_coe.1 ha)).2
    have hb : b.val < D + k ∨ b.val = 15 := (mem_filter.1 (mem_coe.1 hb)).2
    apply Fin.ext
    by_cases a1 : a.val < D <;> by_cases b1 : b.val < D
    · rw [s0f a a1, s0f b b1] at hab
      simpa using congrArg Fin.val (fi hab)
    · exfalso
      by_cases b2 : b.val - D < k
      · rw [s0f a a1, s0g b b1 b2] at hab; exact (gv _).1 (hab ▸ fv _)
      · rw [s0f a a1, s0v b (by omega)] at hab; exact G.loopless.irrefl v (hab ▸ fv ⟨a, a1⟩)
    · exfalso
      by_cases a2 : a.val - D < k
      · rw [s0f b b1, s0g a a1 a2] at hab; exact (gv _).1 (hab ▸ fv _)
      · rw [s0f b b1, s0v a (by omega)] at hab; exact G.loopless.irrefl v (hab ▸ fv ⟨b, b1⟩)
    · by_cases a2 : a.val - D < k <;> by_cases b2 : b.val - D < k
      · rw [s0g a a1 a2, s0g b b1 b2] at hab
        have := congrArg Fin.val (gi hab); simp only at this; omega
      · rw [s0g a a1 a2, s0v b (by omega)] at hab; exact absurd hab (gv _).2
      · rw [s0g b b1 b2, s0v a (by omega)] at hab; exact absurd hab.symm (gv _).2
      · omega
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin 16) (t := (univ : Finset (Fin 16))) (by simp) (s := S) (f := s0) (subset_univ _) hinj
  let σ : ℕ → Fin 16 := fun a => if h : a < 16 then (e ⟨a, h⟩ : Fin 16) else v
  have σe : ∀ a, ∀ h : a < 16, σ a = (e ⟨a, h⟩ : Fin 16) := fun a h => by simp only [σ, dif_pos h]
  have σi : ∀ a < 16, ∀ b < 16, σ a = σ b → a = b := by
    intro a ha b hb hab
    rw [σe a ha, σe b hb] at hab
    simpa using congrArg Fin.val (e.injective (Subtype.ext hab))
  have σf : ∀ a, ∀ h : a < D, σ a = f ⟨a, h⟩ := fun a h => by
    rw [σe a (by omega), he _ (mem_filter.2 ⟨mem_univ _, .inl (show a < D + k by omega)⟩), s0f _ h]
  have σg : ∀ a, ∀ h : a < k, σ (D + a) = g ⟨a, h⟩ := fun a h => by
    rw [σe _ (show D + a < 16 by omega), he _ (mem_filter.2 ⟨mem_univ _, .inl (show D + a < D + k by omega)⟩), s0g _ (by simp) (by simpa using h)]
    congr 1; exact Fin.ext (by simp)
  have σv : σ 15 = v := by
    rw [σe 15 (by omega), he _ (mem_filter.2 ⟨mem_univ _, .inr rfl⟩), s0v _ rfl]
  -- all neighbours of `v` are among the first `D`
  have nb : ∀ w, G.Adj v w → ∃ x, f x = w := by
    have sub : univ.image f ⊆ univ.filter (G.Adj v) := fun w hw => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hw; exact mem_filter.2 ⟨mem_univ _, fv x⟩
    have eq := eq_of_subset_of_card_le sub (by rw [dv, card_image_of_injective _ fi]; simp)
    intro w hw
    have : w ∈ univ.image f := by rw [eq]; exact mem_filter.2 ⟨mem_univ _, hw⟩
    obtain ⟨x, -, h⟩ := mem_image.1 this; exact ⟨x, h⟩
  let adj : ℕ → ℕ → Bool := fun a b => decide (a < 16 ∧ b < 16 ∧ G.Adj (σ a) (σ b))
  have adj_iff : ∀ a < 16, ∀ b < 16, (adj a b = true ↔ G.Adj (σ a) (σ b)) := fun a ha b hb => by simp [adj, ha, hb]
  have eqb : ∀ a < 16, ∀ b < 16, ∀ c : Bool, (G.Adj (σ a) (σ b) ↔ c = true) → adj a b = c := fun a ha b hb c h =>
    Bool.eq_iff_iff.2 ((adj_iff a ha b hb).trans h)
  refine hc adj ⟨fun a b => ?_, fun m p h6 r0 h => ?_, fun h => ?_, fun h => ?_, ?_⟩ ⟨fun a ha => ?_, fun a h1 h2 => ?_, fun a b hab hb => ?_, fun a b ha hab hb => ?_⟩
  · simp only [adj]; congr 1; rw [G.adj_comm]; exact propext ⟨fun ⟨x, y, z⟩ => ⟨y, x, z⟩, fun ⟨x, y, z⟩ => ⟨y, x, z⟩⟩
  · obtain ⟨S, c, r⟩ := set_of_occurs σi adj_iff h (regular r0)
    exact hG.reg ⟨S, c.symm ▸ h6, _, fun v hv => by convert r v hv⟩
  · obtain ⟨S, c, r⟩ := set_of_occurs σi adj_iff h reg4
    exact Small.clique (d := 3) c (fun v hv => by convert r v hv) hG.clique
  · obtain ⟨S, c, r⟩ := set_of_occurs σi adj_iff h reg5
    exact Small.indep c (fun v hv => by convert r v hv) hG.indep
  · rintro ⟨w, hw, u, mono, hu⟩
    let t : Fin (D + 1) → Fin 16 := fun a => σ (u a)
    have ti : Function.Injective t := by
      intro a b hab
      have e := σi _ (hu a a.2).1 _ (hu b b.2).1 hab
      rcases Nat.lt_trichotomy a.val b.val with h | h | h
      · exact absurd e (mono a b h b.2).ne
      · exact Fin.ext h
      · exact absurd e (mono b a h a.2).ne'
    have : (univ.image t).card ≤ (univ.filter (G.Adj (σ w))).card := card_le_card fun x hx => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      exact mem_filter.2 ⟨mem_univ _, (adj_iff w hw _ (hu a a.2).1).1 (hu a a.2).2.2⟩
    rw [card_image_of_injective _ ti] at this
    have := mx (σ w)
    simp only [card_univ, Fintype.card_fin] at *
    omega
  · rw [adj_iff a (by omega) 15 (by omega), σv, σf a ha, G.adj_comm]; exact fv _
  · refine eqb a (by omega) 15 (by omega) false ⟨fun h => ?_, fun h => by cases h⟩
    rw [σv, G.adj_comm] at h
    obtain ⟨x, hx⟩ := nb _ h
    rw [← σf x x.2] at hx
    have := σi _ (by omega) _ (by omega) hx
    have := x.2; omega
  · refine eqb a (by omega) b (by omega) _ ?_
    rw [σf a (by omega), σf b hb, G.adj_comm, ← fA ⟨b, hb⟩ ⟨a, by omega⟩ (by simp [Fin.ext_iff]; omega)]
    simp only [nbit, tri, if_pos hab]
    cases A.testBit (b * (b - 1) / 2 + a) <;> simp
  · refine eqb a (by omega) b (by omega) _ ?_
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (show D ≤ b by omega)
    rw [σg a' (by omega), σg b' (by omega), G.adj_comm, ← gB ⟨b', by omega⟩ ⟨a', by omega⟩ (by simp [Fin.ext_iff]; omega)]
    simp only [nbit, tri, if_pos (show a' < b' by omega), Nat.add_sub_cancel_left]
    cases B.testBit (b' * (b' - 1) / 2 + a') <;> simp

end N113.Glue16

#print axioms N113.Glue16.core
