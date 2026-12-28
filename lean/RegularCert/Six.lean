import RegularCert.Local
import RegularCert.Consequences
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# The certificates for six vertices, and the other small ones

`FullCertificate` has every kind of line. The theorems at the end are the statements of the claim files, one for each
kind of claim. As in `Main.lean`, each hypothesis is something this library does not prove:
* `neg`: every window total is negative (`score9`, over the windows from `geng`);
* `loc`, `none16`: the local sums are `>= 0` for every graph of the local list, and the list ends at 15 vertices
  (`local_check`, `jenum`);
* `caps`: the cap values;
* `degrees`: a degree theorem from elsewhere ([D26]), only where it is named.
-/

namespace RegularCert

open Finset
open scoped Classical

theorem compl_comap {V W : Type*} (G : SimpleGraph V) {f : W → V} (hf : Function.Injective f) :
    (G.comap f)ᶜ = Gᶜ.comap f := by
  ext a b; simp [SimpleGraph.compl_adj, hf.eq_iff]

/-! ## The local list -/

/-- `J` has four vertices that induce a 4-cycle: a 2-regular graph on four vertices. -/
def HasC4 {V : Type*} (J : SimpleGraph V) : Prop :=
  ∃ S : Finset V, S.card = 4 ∧ ∀ v ∈ S, (S.filter (J.Adj v)).card = 2

/-- The graphs of the local list: no induced 4-cycle, no clique on `p` vertices, no independent set on `q` vertices, no
regular induced subgraph on six vertices. The full list is `p = 5`, `q = 6`. -/
def Allowed (p q : ℕ) {V : Type*} (J : SimpleGraph V) : Prop :=
  ¬ HasC4 J ∧ J.CliqueFree p ∧ Jᶜ.CliqueFree q ∧ ¬ HasReg J 6

/-- The local inequality for every graph of the list. -/
def LocalTerm.ListOK (T : LocalTerm) (p q : ℕ) : Prop :=
  ∀ m ≤ 15, ∀ J : SimpleGraph (Fin m), Allowed p q J → 0 ≤ T.localSum J univ

theorem isNClique_map {V W : Type*} {G : SimpleGraph V} (e : W ↪ V) {k : ℕ} {S : Finset W}
    (h : (G.comap e).IsNClique k S) : G.IsNClique k (S.map e) := by
  refine ⟨fun x hx y hy ne => ?_, by simpa using h.card_eq⟩
  obtain ⟨a, ha, rfl⟩ := mem_map.1 (mem_coe.1 hx)
  obtain ⟨b, hb, rfl⟩ := mem_map.1 (mem_coe.1 hy)
  exact h.isClique ha hb fun e' => ne (by rw [e'])

theorem cliqueFree_comap {V W : Type*} {G : SimpleGraph V} (e : W ↪ V) {k : ℕ} (h : G.CliqueFree k) :
    (G.comap e).CliqueFree k := fun _ hS => h _ (isNClique_map e hS)

theorem HasC4.of_comap {V W : Type*} {J : SimpleGraph V} (e : W ↪ V) (h : HasC4 (J.comap e)) : HasC4 J := by
  obtain ⟨S, c, r⟩ := h
  refine ⟨S.map e, by simpa using c, fun x hx => ?_⟩
  obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
  rw [filter_map, card_map]
  exact r w hw

theorem Allowed.comap {p q : ℕ} {V W : Type*} {J : SimpleGraph V} (h : Allowed p q J) (e : W ↪ V) :
    Allowed p q (J.comap e) :=
  ⟨fun c => h.1 (c.of_comap e), cliqueFree_comap e h.2.1,
    by rw [compl_comap J e.injective]; exact cliqueFree_comap e h.2.2.1, fun r => h.2.2.2 (r.of_comap e)⟩

theorem not_cliqueFree_six {V : Type*} {G : SimpleGraph V} (h : ¬ HasReg G 6) : G.CliqueFree 6 :=
  fun S hS => h (HasHom.hasReg ⟨S, .inl hS⟩)

/-- Two non-adjacent vertices and a 4-cycle in their common neighbourhood induce a 4-regular graph on six vertices. -/
theorem no_C4_common {V : Type*} [Fintype V] {G : SimpleGraph V} (h : ¬ HasReg G 6) {a b : V} (ne : a ≠ b)
    (nadj : ¬ G.Adj a b) {S : Finset V} (sub : S ⊆ LocalTerm.common G a b) (c : S.card = 4) :
    ¬ ∀ v ∈ S, (S.filter (G.Adj v)).card = 2 := by
  intro r
  have adj : ∀ x ∈ S, G.Adj a x ∧ G.Adj b x := fun x hx => (mem_filter.1 (sub hx)).2
  have ha : a ∉ S := fun hx => G.loopless.irrefl _ (adj a hx).1
  have hb : b ∉ S := fun hx => G.loopless.irrefl _ (adj b hx).2
  have hab : a ∉ insert b S := by simp [ne, ha]
  refine h ⟨insert a (insert b S), by rw [card_insert_of_notMem hab, card_insert_of_notMem hb, c], 4, ?_⟩
  have all : ∀ y, (∀ x ∈ S, G.Adj y x) → S.filter (G.Adj y) = S := fun y hy => filter_true_of_mem hy
  intro v hv
  rcases mem_insert.1 hv with rfl | hv
  · rw [filter_insert, if_neg (G.loopless.irrefl _), filter_insert, if_neg nadj, all _ fun x hx => (adj x hx).1, c]
  rcases mem_insert.1 hv with rfl | hv
  · rw [filter_insert, if_neg fun e => nadj e.symm, filter_insert, if_neg (G.loopless.irrefl _),
      all _ fun x hx => (adj x hx).2, c]
  · rw [filter_insert, if_pos (adj v hv).1.symm, filter_insert, if_pos (adj v hv).2.symm,
      card_insert_of_notMem (by simp [ne, ha]), card_insert_of_notMem (by simp [hb]), r v hv]

/-- **The local list is enough**: if the local sum is `>= 0` for every graph of the list, the local terms are valid for
every graph with no regular induced subgraph on six vertices (and without the cliques and independent sets named). -/
theorem LocalTerm.valid_of_list (T : LocalTerm) {p q : ℕ} (hp : p ≤ 5) (hq : q ≤ 6) (ok : T.ListOK p q)
    (none16 : ∀ J : SimpleGraph (Fin 16), ¬ Allowed 5 6 J) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (reg : ¬ HasReg G 6) (clique : G.CliqueFree (p + 1)) (indep : Gᶜ.CliqueFree q) : T.Valid G := by
  intro a b ne nadj
  let C := common G a b
  let e : Fin C.card ↪ V := C.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have mem : ∀ i, e i ∈ C := fun i => (C.equivFin.symm i).2
  have hC : C = univ.map e := by
    ext x
    refine ⟨fun hx => mem_map.2 ⟨C.equivFin ⟨x, hx⟩, mem_univ _, by simp [e]⟩, fun hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact mem i
  have subC : ∀ S : Finset (Fin C.card), S.map e ⊆ C := fun S x hx => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact mem i
  have allowed : Allowed p q (G.comap e) := by
    refine ⟨?_, ?_, ?_, fun r => reg (r.of_comap e)⟩
    · rintro ⟨S, c, r⟩
      refine no_C4_common reg ne nadj (subC S) (by simpa using c) fun x hx => ?_
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
      rw [filter_map, card_map]
      exact r w hw
    · intro S hS
      exact clique _ ((isNClique_map e hS).insert fun x hx => (mem_filter.1 (subC S hx)).2.1)
    · rw [compl_comap G e.injective]; exact cliqueFree_comap e indep
  have small : C.card ≤ 15 := by
    by_contra big
    have := allowed.comap (Fin.castLEEmb (by omega : 16 ≤ C.card))
    exact none16 _ ⟨this.1, this.2.1.mono hp, this.2.2.1.mono hq, this.2.2.2⟩
  change 0 ≤ T.localSum G C
  rw [hC, localSum_map]
  exact ok _ small _ allowed

/-! ## Certificates with every kind of line -/

/-- Square and cap lines, local terms (`pool 2`), local terms for the other side (`poolc 2`), degree lines. -/
structure FullCertificate extends Certificate where
  locals : List LocalTerm
  colocals : List LocalTerm
  degs : List DegTerm

namespace FullCertificate

variable (C : FullCertificate)

/-- The score of an ordered sample. A `poolc` term of `H` is a local term of the complement of `H`. -/
noncomputable def score (n : ℕ) (H : SimpleGraph (Fin 9)) : ℤ :=
  C.toCertificate.score n H + (C.locals.map fun T => T.score n H).sum +
    (C.colocals.map fun T => T.score n Hᶜ).sum + (C.degs.map fun T => T.score n H).sum

/-- The window total in one orientation (families `eq656`, `ge656`). -/
noncomputable def total1 (n : ℕ) (H : SimpleGraph (Fin 9)) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 9), C.score n (H.comap σ)

/-- The window total in both orientations (all other families). -/
noncomputable def total (n : ℕ) (H : SimpleGraph (Fin 9)) : ℤ := C.total1 n H + C.total1 n Hᶜ

theorem total1_comap (n : ℕ) (H : SimpleGraph (Fin 9)) (τ : Equiv.Perm (Fin 9)) :
    C.total1 n (H.comap τ) = C.total1 n H := by
  unfold total1
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) fun σ : Equiv.Perm (Fin 9) => C.score n (H.comap σ)]
  refine sum_congr rfl fun σ _ => ?_
  rw [SimpleGraph.comap_comap]
  rfl

theorem total_comap (n : ℕ) (H : SimpleGraph (Fin 9)) (τ : Equiv.Perm (Fin 9)) :
    C.total n (H.comap τ) = C.total n H := by
  rw [total, total, compl_comap H τ.injective, total1_comap, total1_comap]

theorem total_compl (n : ℕ) (H : SimpleGraph (Fin 9)) : C.total n Hᶜ = C.total n H := by
  rw [total, total, compl_compl, add_comm]

/-- What the lines of a certificate assume of a host graph. -/
def Valid {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (∀ T ∈ C.caps, T.Valid G) ∧ (∀ T ∈ C.locals, T.Valid G) ∧ (∀ T ∈ C.colocals, T.Valid Gᶜ) ∧
    ∀ T ∈ C.degs, T.Valid G

theorem sum_list_nonneg {α β : Type*} [Fintype β] (l : List α) (s : α → β → ℤ) (h : ∀ t ∈ l, 0 ≤ ∑ v, s t v) :
    0 ≤ ∑ v, (l.map fun t => s t v).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    exact add_nonneg (h t (by simp)) (ih fun t ht => h t (by simp [ht]))

theorem sum_score_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (valid : C.Valid G) :
    0 ≤ ∑ v : Fin 9 ↪ V, C.score (Fintype.card V) (G.comap v) := by
  obtain ⟨caps, loc, coloc, degs⟩ := valid
  simp only [score, sum_add_distrib]
  refine add_nonneg (add_nonneg (add_nonneg (C.toCertificate.sum_score_nonneg G caps) ?_) ?_) ?_
  · exact sum_list_nonneg C.locals (fun T (v : Fin 9 ↪ V) => T.score _ (G.comap v))
      fun T hT => T.sum_nonneg G (loc T hT)
  · refine sum_list_nonneg C.colocals (fun T (v : Fin 9 ↪ V) => T.score _ (G.comap v)ᶜ) fun T hT => ?_
    simp only [fun v : Fin 9 ↪ V => compl_comap G v.injective]
    exact T.sum_nonneg Gᶜ (coloc T hT)
  · exact sum_list_nonneg C.degs (fun T (v : Fin 9 ↪ V) => T.score _ (G.comap v))
      fun T hT => T.sum_nonneg G (degs T hT)

theorem sum_total1_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (valid : C.Valid G) :
    0 ≤ ∑ v : Fin 9 ↪ V, C.total1 (Fintype.card V) (G.comap v) := by
  unfold total1
  rw [sum_comm]
  refine Finset.sum_nonneg fun σ _ => ?_
  let e : (Fin 9 ↪ V) ≃ (Fin 9 ↪ V) := Equiv.embeddingCongr σ.symm (Equiv.refl V)
  refine (C.sum_score_nonneg G valid).trans_eq ?_
  rw [← e.sum_comp fun v => C.score (Fintype.card V) (G.comap v)]
  refine sum_congr rfl fun v _ => ?_
  rw [SimpleGraph.comap_comap]
  congr 2

/-- **One orientation**: if every window with property `P` has a negative total and the lines are valid for `G`, some
nine vertices of `G` induce a window without property `P`. -/
theorem exists_window1 {n : ℕ} (h9 : 9 ≤ n) (P : SimpleGraph (Fin 9) → Prop) (neg : ∀ H, P H → C.total1 n H < 0)
    (G : SimpleGraph (Fin n)) (valid : C.Valid G) : ∃ v : Fin 9 ↪ Fin n, ¬ P (G.comap v) := by
  by_contra none
  have all : ∀ v : Fin 9 ↪ Fin n, P (G.comap v) := fun v => by_contra fun h => none ⟨v, h⟩
  have ne : Nonempty (Fin 9 ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h9)
  have h := C.sum_total1_nonneg G valid
  rw [Fintype.card_fin] at h
  exact absurd h (not_le.2 (Finset.sum_neg (fun v _ => neg _ (all v)) univ_nonempty))

/-- **Both orientations.** -/
theorem exists_window {n : ℕ} (h9 : 9 ≤ n) (P : SimpleGraph (Fin 9) → Prop) (neg : ∀ H, P H → C.total n H < 0)
    (G : SimpleGraph (Fin n)) (valid : C.Valid G) (valid' : C.Valid Gᶜ) :
    ∃ v : Fin 9 ↪ Fin n, ¬ P (G.comap v) := by
  by_contra none
  have all : ∀ v : Fin 9 ↪ Fin n, P (G.comap v) := fun v => by_contra fun h => none ⟨v, h⟩
  have ne : Nonempty (Fin 9 ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h9)
  have h := add_nonneg (C.sum_total1_nonneg G valid) (C.sum_total1_nonneg Gᶜ valid')
  rw [Fintype.card_fin, ← sum_add_distrib] at h
  refine absurd h (not_le.2 (Finset.sum_neg (fun v _ => ?_) univ_nonempty))
  have := neg _ (all v)
  rwa [total, compl_comap G v.injective] at this

end FullCertificate

/-! ## The statements of the claim files -/

/-- No graph on 16 vertices belongs to the local list (`jenum`). -/
def None16 : Prop := ∀ J : SimpleGraph (Fin 16), ¬ Allowed 5 6 J

/-- Every degree of `G` lies in `[a, b]`. -/
def DegIn (a b : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := DegTerm.Valid ⟨a, b, 0⟩ G

/-- The lines of an `eq6` or `ge6` certificate: squares, local terms valid on the whole local list, and degree lines for the
range `[a, b]`. -/
structure IsSix (C : FullCertificate) (a b : ℕ) : Prop where
  noCaps : C.caps = []
  noColocals : C.colocals = []
  loc : ∀ T ∈ C.locals, T.ListOK 5 6
  degs : ∀ T ∈ C.degs, T.a = a ∧ T.b = b

theorem IsSix.valid {C : FullCertificate} {a b : ℕ} (h : IsSix C a b) (none16 : None16) {V : Type*} [Fintype V]
    {G : SimpleGraph V} (reg : ¬ HasReg G 6) (deg : C.degs = [] ∨ DegIn a b G) : C.Valid G := by
  refine ⟨by simp [h.noCaps], fun T hT => ?_, by simp [h.noColocals], fun T hT => ?_⟩
  · exact T.valid_of_list le_rfl le_rfl (h.loc T hT) none16 reg (not_cliqueFree_six reg)
      (not_cliqueFree_six fun r => reg (by simpa using r.compl))
  · rcases deg with deg | deg
    · simp [deg] at hT
    · obtain ⟨rfl, rfl⟩ := h.degs T hT
      exact deg

/-- Everything the `eq6` and `ge6` claims have in common: a graph with no regular induced subgraph on six vertices (and all
degrees in `[a, b]`, if there is a degree line) has a window outside the list `P`. -/
theorem IsSix.window {C : FullCertificate} {a b n : ℕ} (h : IsSix C a b) (none16 : None16) (h9 : 9 ≤ n)
    (P : SimpleGraph (Fin 9) → Prop) (neg : ∀ H, P H → C.total n H < 0) {G : SimpleGraph (Fin n)}
    (reg : ¬ HasReg G 6) (deg : C.degs = [] ∨ a + b + 1 = n ∧ DegIn a b G) :
    ∃ v : Fin 9 ↪ Fin n, ¬ P (G.comap v) :=
  C.exists_window h9 P neg G (h.valid none16 reg (deg.imp_right And.right))
    (h.valid none16 (fun r => reg (by simpa using r.compl))
      (deg.imp_right fun d => DegTerm.Valid.compl _ (by simpa using d.1) d.2))

theorem not_hasReg_of_ge {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : ¬ HasRegGE G k) : ¬ HasReg G k :=
  fun ⟨S, e, r⟩ => h ⟨S, e.ge, r⟩

/-- `N_6 <= n` (`cert_eq6_n36`: `n = 36`). -/
theorem eq6_bound (C : FullCertificate) {n : ℕ} (h9 : 9 ≤ n) (six : IsSix C 0 0) (nodeg : C.degs = [])
    (none16 : None16) (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasReg H 6 → C.total n H < 0) :
    ∀ m ≥ n, ∀ G : SimpleGraph (Fin m), HasReg G 6 := fun m hm G => by
  by_contra h
  have reg : ¬ HasReg (G.comap (Fin.castLEEmb hm)) 6 := fun r => h (r.of_comap _)
  obtain ⟨v, hv⟩ := six.window none16 h9 _ neg reg (.inl nodeg)
  exact reg ((not_not.1 hv).of_comap v)

/-- Six vertices exactly, with a degree line (`cert_eq6_n35_deg15_19`, `n34_deg14_19`, `n33_deg14_18`): a graph on `n`
vertices with no regular induced subgraph on six vertices has a vertex of degree outside `[a, b]`. -/
theorem eq6_degree (C : FullCertificate) {n a b : ℕ} (h9 : 9 ≤ n) (hab : a + b + 1 = n) (six : IsSix C a b)
    (none16 : None16) (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasReg H 6 → C.total n H < 0)
    (G : SimpleGraph (Fin n)) (reg : ¬ HasReg G 6) : ¬ DegIn a b G := fun deg => by
  obtain ⟨v, hv⟩ := six.window none16 h9 _ neg reg (.inr ⟨hab, deg⟩)
  exact reg ((not_not.1 hv).of_comap v)

/-- `F` is an induced subgraph of `G`. -/
def Contains {m : ℕ} (F : SimpleGraph (Fin m)) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ e : Fin m ↪ V, G.comap e = F

theorem Contains.of_comap {m : ℕ} {F : SimpleGraph (Fin m)} {V W : Type*} {G : SimpleGraph V} (v : W ↪ V)
    (h : Contains F (G.comap v)) : Contains F G := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.trans v, by rw [SimpleGraph.comap_comap]; rfl⟩

/-- The disjoint union of a triangle (0, 1, 2) and a 4-cycle (3, 4, 5, 6). -/
def K3C4 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(3, 4), s(4, 5), s(5, 6), s(6, 3)}

/-- Restricted windows `noC7` and `noK3C4` (`F = SimpleGraph.cycleGraph 7` and `F = K3C4`, `n = 35`): a graph on `n` vertices with
no regular induced subgraph on six vertices contains `F` or its complement as an induced subgraph. -/
theorem eq6_contains (C : FullCertificate) {n m : ℕ} (F : SimpleGraph (Fin m)) (h9 : 9 ≤ n) (six : IsSix C 0 0)
    (nodeg : C.degs = []) (none16 : None16)
    (neg : ∀ H : SimpleGraph (Fin 9), (¬ HasReg H 6 ∧ ¬ Contains F H ∧ ¬ Contains Fᶜ H) → C.total n H < 0)
    (G : SimpleGraph (Fin n)) (reg : ¬ HasReg G 6) : Contains F G ∨ Contains Fᶜ G := by
  obtain ⟨v, hv⟩ := six.window none16 h9 _ neg reg (.inl nodeg)
  by_contra h
  exact hv ⟨fun r => reg (r.of_comap v), fun c => h (.inl (c.of_comap v)), fun c => h (.inr (c.of_comap v))⟩

/-- Restricted windows `no8` (`n = 35`): a graph on `n` vertices with no regular induced subgraph on six vertices has one on
eight vertices. -/
theorem eq6_no8 (C : FullCertificate) {n : ℕ} (h9 : 9 ≤ n) (six : IsSix C 0 0) (nodeg : C.degs = [])
    (none16 : None16) (neg : ∀ H : SimpleGraph (Fin 9), (¬ HasReg H 6 ∧ ¬ HasReg H 8) → C.total n H < 0)
    (G : SimpleGraph (Fin n)) (reg : ¬ HasReg G 6) : HasReg G 8 := by
  obtain ⟨v, hv⟩ := six.window none16 h9 _ neg reg (.inl nodeg)
  by_contra h
  exact hv ⟨fun r => reg (r.of_comap v), fun r => h (r.of_comap v)⟩

/-- `N_{>=6} <= n` (`cert_ge6_n32`: `n = 32`). -/
theorem ge6_bound (C : FullCertificate) {n : ℕ} (h9 : 9 ≤ n) (six : IsSix C 0 0) (nodeg : C.degs = [])
    (none16 : None16) (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasRegGE H 6 → C.total n H < 0) :
    ∀ m ≥ n, ∀ G : SimpleGraph (Fin m), HasRegGE G 6 := fun _ hm => forall_hasRegGE_mono hm fun G => by
  by_contra h
  obtain ⟨v, hv⟩ := six.window none16 h9 _ neg (not_hasReg_of_ge h) (.inl nodeg)
  exact h ((not_not.1 hv).of_comap v)

/-- At least six vertices, with a degree line (`cert_ge6_n31_deg13_17`, `n30_deg12_17`, `n29_deg12_16`). -/
theorem ge6_degree (C : FullCertificate) {n a b : ℕ} (h9 : 9 ≤ n) (hab : a + b + 1 = n) (six : IsSix C a b)
    (none16 : None16) (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasRegGE H 6 → C.total n H < 0)
    (G : SimpleGraph (Fin n)) (reg : ¬ HasRegGE G 6) : ¬ DegIn a b G := fun deg => by
  obtain ⟨v, hv⟩ := six.window none16 h9 _ neg (not_hasReg_of_ge reg) (.inr ⟨hab, deg⟩)
  exact reg ((not_not.1 hv).of_comap v)

/-- `N_{>=6} <= n` with a degree theorem (`n = 31` and `30`, with the theorem of [D26]). -/
theorem ge6_bound_of_degrees (C : FullCertificate) {n a b : ℕ} (h9 : 9 ≤ n) (hab : a + b + 1 = n)
    (six : IsSix C a b) (none16 : None16) (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasRegGE H 6 → C.total n H < 0)
    (degrees : ∀ G : SimpleGraph (Fin n), ¬ HasRegGE G 6 → DegIn a b G) :
    ∀ m ≥ n, ∀ G : SimpleGraph (Fin m), HasRegGE G 6 := fun _ hm => forall_hasRegGE_mono hm fun G => by
  by_contra h
  exact ge6_degree C h9 hab six none16 neg G h (degrees G h)

/-- `N_6(5,6) <= n` (`cert_eq656_n32`, one orientation): a graph on `n` vertices has a `K5` or a regular induced subgraph on
exactly six vertices. -/
theorem eq656_bound (C : FullCertificate) {n : ℕ} (h9 : 9 ≤ n) (noCaps : C.caps = []) (nodeg : C.degs = [])
    (loc : ∀ T ∈ C.locals, T.ListOK 4 6) (coloc : ∀ T ∈ C.colocals, T.ListOK 5 5) (none16 : None16)
    (neg : ∀ H : SimpleGraph (Fin 9), (¬ HasReg H 6 ∧ H.CliqueFree 5) → C.total1 n H < 0)
    (G : SimpleGraph (Fin n)) : HasReg G 6 ∨ ¬ G.CliqueFree 5 := by
  by_contra h
  obtain ⟨reg, k5⟩ := not_or.1 h
  have k5 := not_not.1 k5
  have reg' : ¬ HasReg Gᶜ 6 := fun r => reg (by simpa using r.compl)
  obtain ⟨v, hv⟩ := C.exists_window1 h9 _ neg G ⟨by simp [noCaps],
    fun T hT => T.valid_of_list (by norm_num) le_rfl (loc T hT) none16 reg k5 (not_cliqueFree_six reg'),
    fun T hT => T.valid_of_list le_rfl (by norm_num) (coloc T hT) none16 reg' (not_cliqueFree_six reg')
      (by simpa using k5), by simp [nodeg]⟩
  exact hv ⟨fun r => reg (r.of_comap v), cliqueFree_comap v k5⟩

/-- `N_{>=6}(5,6) <= n` (`cert_ge656_n29`, one orientation, squares and caps): a graph on `n` vertices has a `K5` or a regular
induced subgraph on at least six vertices. -/
theorem ge656_bound (C : FullCertificate) {n : ℕ} (h9 : 9 ≤ n) (noLoc : C.locals = []) (noColoc : C.colocals = [])
    (nodeg : C.degs = [])
    (caps : ∀ T ∈ C.caps, ∀ G : SimpleGraph (Fin n), ¬ HasRegGE G 6 → G.CliqueFree 5 → T.Valid G)
    (neg : ∀ H : SimpleGraph (Fin 9), (¬ HasRegGE H 6 ∧ H.CliqueFree 5) → C.total1 n H < 0)
    (G : SimpleGraph (Fin n)) : HasRegGE G 6 ∨ ¬ G.CliqueFree 5 := by
  by_contra h
  obtain ⟨reg, k5⟩ := not_or.1 h
  have k5 := not_not.1 k5
  obtain ⟨v, hv⟩ := C.exists_window1 h9 _ neg G
    ⟨fun T hT => caps T hT G reg k5, by simp [noLoc], by simp [noColoc], by simp [nodeg]⟩
  exact hv ⟨fun r => reg (r.of_comap v), cliqueFree_comap v k5⟩

/-- `N_{>=5} <= n` from squares alone (`cert_ge5_n17`). -/
theorem ge5_bound (C : Certificate) {n : ℕ} (h9 : 9 ≤ n) (noCaps : C.caps = [])
    (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasRegGE H 5 → C.total n H < 0) :
    ∀ m ≥ n, ∀ G : SimpleGraph (Fin m), HasRegGE G 5 := fun _ hm =>
  forall_hasRegGE_mono hm (C.hasRegGE h9 neg (by simp [noCaps]))

/-- `N_5 <= n` from squares alone (`cert_eq5_n23`). -/
theorem eq5_bound (C : Certificate) {n : ℕ} (h9 : 9 ≤ n) (noCaps : C.caps = [])
    (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasReg H 5 → C.total n H < 0) :
    ∀ m ≥ n, ∀ G : SimpleGraph (Fin m), HasReg G 5 := fun _ hm G =>
  (C.hasReg h9 neg (by simp [noCaps]) (G.comap (Fin.castLEEmb hm))).of_comap _

end RegularCert
