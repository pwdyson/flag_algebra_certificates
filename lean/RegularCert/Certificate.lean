import RegularCert.Defs
import RegularCert.Sampling
import Mathlib.Logic.Equiv.Embedding
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Square terms, cap terms, and what a certificate proves

A score is an integer function of a labelled graph on `Fin 9` (the ordered sample `v_1, .., v_9` is `0, .., 8` here).
`SquareTerm.score` and `CapTerm.score` are the terms of a certificate file, as in METHOD.md, "Encoding".
-/

namespace RegularCert

open Finset
open scoped Classical

/-! ## Square terms -/

/-- A square line: `r` roots that induce `root`, tails of `k` vertices, a weight `w >= 0`, and a function `f` of the graph
on roots and tail that does not depend on the order of the tail. -/
structure SquareTerm where
  r : ℕ
  k : ℕ
  fits : r + 2 * k ≤ 9
  root : SimpleGraph (Fin r)
  w : ℕ
  f : SimpleGraph (Fin r ⊕ Fin k) → ℤ
  symm : ∀ (σ : Equiv.Perm (Fin k)) (H : SimpleGraph (Fin r ⊕ Fin k)), f (H.comap (Sum.map id σ)) = f H

namespace SquareTerm

variable (T : SquareTerm)

/-- The roots are the first `r` vertices of the sample. -/
def rootPos (i : Fin T.r) : Fin 9 := ⟨i, by have := T.fits; omega⟩

/-- Roots, and the `k` vertices of the sample from place `r + s` on. `s = 0` is the tail `A`; `s = k - j` is `B_j`: the
last `j` vertices of `A` and the `k - j` after them. -/
def pos (s : ℕ) : Fin T.r ⊕ Fin T.k → Fin 9 :=
  Sum.elim T.rootPos fun i => ⟨T.r + min s T.k + i, by have := T.fits; omega⟩

/-- The value of a square line on one ordered sample, for a host graph on `n` vertices. -/
noncomputable def score (n : ℕ) (H : SimpleGraph (Fin 9)) : ℤ :=
  if H.comap T.rootPos = T.root then
    T.w * (T.f (H.comap (T.pos 0)) * ∑ j ∈ range (T.k + 1),
      (T.k.choose j * (n - T.r - T.k).choose (T.k - j) : ℕ) * T.f (H.comap (T.pos (T.k - j))))
  else 0

end SquareTerm

/-- An ordered sample is `r` vertices and then `9 - r` of the others. -/
noncomputable def splitSample (V : Type*) (r : ℕ) (hr : r ≤ 9) :
    (Fin 9 ↪ V) ≃ Σ ρ : Fin r ↪ V, Fin (9 - r) ↪ ↥(Set.range ρ)ᶜ :=
  (Equiv.embeddingCongr ((finCongr (by omega)).trans finSumFinEquiv.symm : Fin 9 ≃ Fin r ⊕ Fin (9 - r))
    (Equiv.refl V)).trans Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

theorem splitSample_symm_left {V : Type*} {r : ℕ} (hr : r ≤ 9) (ρ : Fin r ↪ V)
    (u : Fin (9 - r) ↪ ↥(Set.range ρ)ᶜ) (i : Fin r) :
    (splitSample V r hr).symm ⟨ρ, u⟩ ⟨i, by omega⟩ = ρ i := by
  have : (⟨i, by omega⟩ : Fin 9) = (finCongr (by omega : r + (9 - r) = 9)) (finSumFinEquiv (Sum.inl i)) := by
    ext; simp
  rw [this]
  simp [splitSample, Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted]
  rfl

theorem splitSample_symm_right {V : Type*} {r : ℕ} (hr : r ≤ 9) (ρ : Fin r ↪ V)
    (u : Fin (9 - r) ↪ ↥(Set.range ρ)ᶜ) (i : Fin (9 - r)) :
    (splitSample V r hr).symm ⟨ρ, u⟩ ⟨r + i, by omega⟩ = u i := by
  have : (⟨r + i, by omega⟩ : Fin 9) = (finCongr (by omega : r + (9 - r) = 9)) (finSumFinEquiv (Sum.inr i)) := by
    ext; simp
  rw [this]
  simp [splitSample, Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted]
  rfl

theorem sum_split {V : Type*} [Fintype V] {r : ℕ} (hr : r ≤ 9) (g : (Fin 9 ↪ V) → ℤ) :
    ∑ v, g v = ∑ ρ : Fin r ↪ V, ∑ u : Fin (9 - r) ↪ ↥(Set.range ρ)ᶜ, g ((splitSample V r hr).symm ⟨ρ, u⟩) := by
  rw [← (splitSample V r hr).symm.sum_comp, Fintype.sum_sigma]

theorem card_rest {V : Type*} [Fintype V] {r : ℕ} (ρ : Fin r ↪ V) :
    Fintype.card ↥(Set.range ρ)ᶜ = Fintype.card V - r := by
  rw [Fintype.card_compl_set, Set.card_range_of_injective ρ.injective, Fintype.card_fin]

/-- `k` consecutive places from `min s k` on. -/
def seg (k m : ℕ) (h : 2 * k ≤ m) (s : ℕ) : Fin k ↪ Fin m :=
  ⟨fun i => ⟨min s k + i, by omega⟩, fun a b e => by ext; simpa using e⟩

theorem card_seg_inter {k m : ℕ} (h : 2 * k ≤ m) {j : ℕ} (hj : j ≤ k) :
    ((univ.map (seg k m h 0)) ∩ (univ.map (seg k m h (k - j)))).card = j := by
  have : (univ.map (seg k m h 0)) ∩ (univ.map (seg k m h (k - j))) =
      (univ : Finset (Fin j)).map (⟨fun i => ⟨k - j + i, by omega⟩, fun a b e => by
        have e : k - j + (a : ℕ) = k - j + b := congrArg Fin.val e
        exact Fin.ext (by omega)⟩ : Fin j ↪ Fin m) := by
    ext x
    simp only [mem_inter, mem_map, mem_univ, true_and, seg, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨a, rfl⟩, b, hb⟩
      have hb := congrArg Fin.val hb
      simp only at hb
      exact ⟨⟨a - (k - j), by omega⟩, by ext; simp only; omega⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨⟨k - j + a, by omega⟩, by ext; simp⟩, ⟨a, by omega⟩, by ext; simp only; omega⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- Two orders of the same set differ by a permutation. -/
theorem exists_perm_of_map_eq {X : Type*} {k : ℕ} (t t' : Fin k ↪ X)
    (h : univ.map t = univ.map t') : ∃ σ : Equiv.Perm (Fin k), ∀ i, t (σ i) = t' i := by
  have : ∀ i, ∃ a, t a = t' i := fun i => by
    have : t' i ∈ univ.map t := h ▸ mem_map_of_mem t' (mem_univ i)
    simpa using this
  choose σ hσ using this
  have inj : Function.Injective σ := fun a b e => t'.injective (by rw [← hσ a, ← hσ b, e])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj), hσ⟩

/-- **A square term has nonnegative sum over all ordered samples of any graph.** -/
theorem SquareTerm.sum_nonneg (T : SquareTerm) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ ∑ v : Fin 9 ↪ V, T.score (Fintype.card V) (G.comap v) := by
  have hr : T.r ≤ 9 := by have := T.fits; omega
  have hm : 2 * T.k ≤ 9 - T.r := by have := T.fits; omega
  rw [sum_split hr]
  refine Finset.sum_nonneg fun ρ _ => ?_
  have roots : ∀ u, ⇑((splitSample V T.r hr).symm ⟨ρ, u⟩) ∘ T.rootPos = ρ := fun u =>
    funext fun i => splitSample_symm_left hr ρ u i
  by_cases root : G.comap ρ = T.root
  swap
  · refine le_of_eq (Finset.sum_eq_zero fun u _ => ?_).symm
    rw [SquareTerm.score, if_neg]
    rwa [SimpleGraph.comap_comap, roots]
  let g : Finset ↥(Set.range ρ)ᶜ → ℤ := fun S =>
    if h : ∃ t : Fin T.k ↪ ↥(Set.range ρ)ᶜ, univ.map t = S then
      T.f (G.comap (Sum.elim ρ fun i => (h.choose i : V))) else 0
  have hg : ∀ t : Fin T.k ↪ ↥(Set.range ρ)ᶜ,
      g (univ.map t) = T.f (G.comap (Sum.elim ρ fun i => (t i : V))) := fun t => by
    have h : ∃ t' : Fin T.k ↪ ↥(Set.range ρ)ᶜ, univ.map t' = univ.map t := ⟨t, rfl⟩
    simp only [g, dif_pos h]
    obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq _ _ h.choose_spec
    rw [← T.symm σ, SimpleGraph.comap_comap]
    congr 2
    ext x; rcases x with x | x
    · rfl
    · simp [hσ]
  have tail : ∀ (u : Fin (9 - T.r) ↪ ↥(Set.range ρ)ᶜ) (s : ℕ),
      T.f ((G.comap ((splitSample V T.r hr).symm ⟨ρ, u⟩)).comap (T.pos s)) =
        g ((univ.map (seg T.k (9 - T.r) hm s)).map u) := fun u s => by
    rw [map_map, hg, SimpleGraph.comap_comap]
    congr 2
    ext x; rcases x with x | x
    · exact splitSample_symm_left hr ρ u x
    · have := splitSample_symm_right hr ρ u (seg T.k (9 - T.r) hm s x)
      refine Eq.trans ?_ this
      change (splitSample V T.r hr).symm ⟨ρ, u⟩ (T.pos s (Sum.inr x)) = _
      congr 1
      ext
      simp only [SquareTerm.pos, Sum.elim_inr, seg, Function.Embedding.coeFn_mk]
      omega
  have eq : ∀ u : Fin (9 - T.r) ↪ ↥(Set.range ρ)ᶜ,
      T.score (Fintype.card V) (G.comap ((splitSample V T.r hr).symm ⟨ρ, u⟩)) =
        T.w * (g ((univ.map (seg T.k (9 - T.r) hm 0)).map u) * ∑ j ∈ range (T.k + 1),
          (T.k.choose j * (Fintype.card ↥(Set.range ρ)ᶜ - T.k).choose (T.k - j) : ℕ) *
            g ((univ.map (seg T.k (9 - T.r) hm (T.k - j))).map u)) := fun u => by
    rw [SquareTerm.score, if_pos, tail, card_rest]
    · simp only [tail]
    · rwa [SimpleGraph.comap_comap, roots]
  simp only [eq]
  rw [← mul_sum]
  exact mul_nonneg (by positivity)
    (sampling_nonneg _ (fun j => univ.map (seg T.k (9 - T.r) hm (T.k - j))) (by simp) (fun j _ => by simp)
      (fun j hj => by convert card_seg_inter hm hj) g)

/-! ## Cap terms -/

/-- A cap line: a graph `S` on `k` vertices, a number `B`, and a weight `w >= 0` for each graph on the first eight vertices
(in a certificate file `w` depends only on the type of that graph). -/
structure CapTerm where
  k : ℕ
  fits : k ≤ 8
  S : SimpleGraph (Fin k)
  B : ℕ
  w : SimpleGraph (Fin 8) → ℕ

namespace CapTerm

variable (T : CapTerm)

/-- What a cap line assumes of a host graph `G`: at most `B` vertices outside an induced copy of `S` are adjacent to none of
its vertices. -/
def Valid {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ ρ : Fin T.k ↪ V, G.comap ρ = T.S →
    (univ.filter fun x => x ∉ Set.range ρ ∧ ∀ a, ¬ G.Adj (ρ a) x).card ≤ T.B

/-- The place of vertex `a` of `S` among the first eight. -/
def pos (a : Fin T.k) : Fin 8 := ⟨a, by have := T.fits; omega⟩

/-- The value of a cap line on one ordered sample, for a host graph on `n` vertices. -/
noncomputable def score (n : ℕ) (H : SimpleGraph (Fin 9)) : ℤ :=
  if H.comap (fun a => (T.pos a).castSucc) = T.S then
    T.w (H.comap Fin.castSucc) * (T.B
      - (univ.filter fun i : Fin 8 => T.k ≤ i ∧ ∀ a, ¬ H.Adj (T.pos a).castSucc i.castSucc).card
      - if ∀ a, ¬ H.Adj (T.pos a).castSucc (Fin.last 8) then (n : ℤ) - 8 else 0)
  else 0

/-- **A cap term has nonnegative sum over all ordered samples of a graph for which the cap holds.** -/
theorem sum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (valid : T.Valid G) :
    0 ≤ ∑ v : Fin 9 ↪ V, T.score (Fintype.card V) (G.comap v) := by
  rw [sum_split (r := 8) (by omega)]
  refine Finset.sum_nonneg fun ρ _ => ?_
  have left : ∀ (u : Fin (9 - 8) ↪ ↥(Set.range ρ)ᶜ) (i : Fin 8),
      (splitSample V 8 (by omega)).symm ⟨ρ, u⟩ i.castSucc = ρ i := fun u i =>
    splitSample_symm_left (by omega) ρ u i
  have right : ∀ (u : Fin (9 - 8) ↪ ↥(Set.range ρ)ᶜ),
      (splitSample V 8 (by omega)).symm ⟨ρ, u⟩ (Fin.last 8) = u ⟨0, by omega⟩ := fun u =>
    splitSample_symm_right (by omega) ρ u ⟨0, by omega⟩
  let σ : Fin T.k ↪ V := ⟨fun a => ρ (T.pos a), fun a b e => by
    have := congrArg Fin.val (ρ.injective e); ext; exact this⟩
  have roots : ∀ u, ⇑((splitSample V 8 (by omega)).symm ⟨ρ, u⟩) ∘ (fun a => (T.pos a).castSucc) = σ := fun u =>
    funext fun a => left u _
  by_cases root : G.comap σ = T.S
  swap
  · refine le_of_eq (Finset.sum_eq_zero fun u _ => ?_).symm
    rw [score, if_neg]
    rwa [SimpleGraph.comap_comap, roots]
  let P8 := univ.filter fun i : Fin 8 => T.k ≤ i ∧ ∀ a, ¬ G.Adj (ρ (T.pos a)) (ρ i)
  let PX := univ.filter fun x : ↥(Set.range ρ)ᶜ => ∀ a, ¬ G.Adj (ρ (T.pos a)) x
  have bound : P8.card + PX.card ≤ T.B := by
    refine le_trans ?_ (valid σ root)
    rw [← card_map ρ, ← card_map (Function.Embedding.subtype _) (s := PX), ← card_union_of_disjoint]
    · refine card_le_card fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and]
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
        refine ⟨?_, h2⟩
        rintro ⟨a, ha⟩
        have := congrArg Fin.val (ρ.injective ha)
        have ha' : (a : ℕ) = i := this
        have := a.isLt
        omega
      · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
        refine ⟨?_, (mem_filter.1 hy).2⟩
        rintro ⟨a, ha⟩
        exact y.2 ⟨_, ha⟩
    · refine disjoint_left.2 fun x hx hy => ?_
      obtain ⟨i, -, rfl⟩ := mem_map.1 hx
      obtain ⟨y, -, hy⟩ := mem_map.1 hy
      exact y.2 ⟨i, hy.symm⟩
  let h : ↥(Set.range ρ)ᶜ → ℤ := fun x => T.w (G.comap ρ) * (T.B - P8.card
    - if ∀ a, ¬ G.Adj (ρ (T.pos a)) x then (Fintype.card V : ℤ) - 8 else 0)
  have eq : ∀ u : Fin (9 - 8) ↪ ↥(Set.range ρ)ᶜ,
      T.score (Fintype.card V) (G.comap ((splitSample V 8 (by omega)).symm ⟨ρ, u⟩)) = h (u ⟨0, by omega⟩) := by
    intro u
    rw [score, if_pos]
    · have e8 : (G.comap ((splitSample V 8 (by omega)).symm ⟨ρ, u⟩)).comap Fin.castSucc = G.comap ρ := by
        rw [SimpleGraph.comap_comap]; congr 1; ext i; exact left u i
      simp only [e8, SimpleGraph.comap_adj, left, right, h, P8]
    · rwa [SimpleGraph.comap_comap, roots]
  letI : Unique (Fin (9 - 8)) := inferInstanceAs (Unique (Fin 1))
  have toX : ∑ u : Fin (9 - 8) ↪ ↥(Set.range ρ)ᶜ, h (u ⟨0, by omega⟩) = ∑ x, h x :=
    Equiv.sum_comp (Equiv.uniqueEmbeddingEquivResult (α := Fin (9 - 8)) (β := ↥(Set.range ρ)ᶜ)) h
  simp only [eq]
  rw [toX]
  have cardX : (Fintype.card ↥(Set.range ρ)ᶜ : ℤ) = (Fintype.card V : ℤ) - 8 := by
    have h8 : 8 ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding ρ
    rw [card_rest]; omega
  have value : ∑ x, h x = T.w (G.comap ρ) *
      ((Fintype.card ↥(Set.range ρ)ᶜ : ℤ) * (T.B - P8.card - PX.card)) := by
    simp only [h, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, ← cardX]
    simp only [PX]; ring
  rw [value]
  have : (0 : ℤ) ≤ T.B - P8.card - PX.card := by omega
  positivity

end CapTerm

/-! ## Certificates -/

/-- The square lines and cap lines of a certificate. -/
structure Certificate where
  squares : List SquareTerm
  caps : List CapTerm

namespace Certificate

variable (C : Certificate)

/-- The score of an ordered sample. -/
noncomputable def score (n : ℕ) (H : SimpleGraph (Fin 9)) : ℤ :=
  (C.squares.map fun T => T.score n H).sum + (C.caps.map fun T => T.score n H).sum

/-- The window total: the scores of all `9!` orderings of `H` and of its complement. This is what `score9` computes. -/
noncomputable def total (n : ℕ) (H : SimpleGraph (Fin 9)) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 9), (C.score n (H.comap σ) + C.score n (Hᶜ.comap σ))

/-- The total does not depend on the labelling of the window, so one labelling of each window is enough. -/
theorem total_comap (n : ℕ) (H : SimpleGraph (Fin 9)) (τ : Equiv.Perm (Fin 9)) :
    C.total n (H.comap τ) = C.total n H := by
  unfold total
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) fun σ : Equiv.Perm (Fin 9) =>
    C.score n (H.comap σ) + C.score n (Hᶜ.comap σ)]
  refine sum_congr rfl fun σ _ => ?_
  have : (H.comap τ)ᶜ = Hᶜ.comap τ := by
    ext a b; simp [SimpleGraph.compl_adj]
  rw [this, SimpleGraph.comap_comap, SimpleGraph.comap_comap]
  rfl

/-- A window and its complement have the same total. -/
theorem total_compl (n : ℕ) (H : SimpleGraph (Fin 9)) : C.total n Hᶜ = C.total n H := by
  unfold total
  refine sum_congr rfl fun σ _ => ?_
  rw [compl_compl, add_comm]

theorem sum_score_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (valid : ∀ T ∈ C.caps, T.Valid G) :
    0 ≤ ∑ v : Fin 9 ↪ V, C.score (Fintype.card V) (G.comap v) := by
  have swap : ∀ {α : Type} (l : List α) (s : α → (Fin 9 ↪ V) → ℤ), (∀ t ∈ l, 0 ≤ ∑ v, s t v) →
      0 ≤ ∑ v, (l.map fun t => s t v).sum := by
    intro α l s
    induction l with
    | nil => simp
    | cons t l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, sum_add_distrib]
      exact add_nonneg (h t (by simp)) (ih fun t ht => h t (by simp [ht]))
  simp only [score, sum_add_distrib]
  exact add_nonneg (swap C.squares (fun T v => T.score _ (G.comap v)) fun T _ => T.sum_nonneg G)
    (swap C.caps (fun T v => T.score _ (G.comap v)) fun T hT => T.sum_nonneg G (valid T hT))

/-- The window totals, summed over all ordered samples of a graph, have a nonnegative sum. -/
theorem sum_total_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (valid : ∀ T ∈ C.caps, T.Valid G)
    (valid' : ∀ T ∈ C.caps, T.Valid Gᶜ) :
    0 ≤ ∑ v : Fin 9 ↪ V, C.total (Fintype.card V) (G.comap v) := by
  unfold total
  rw [sum_comm]
  refine Finset.sum_nonneg fun σ _ => ?_
  rw [sum_add_distrib]
  let e : (Fin 9 ↪ V) ≃ (Fin 9 ↪ V) := Equiv.embeddingCongr σ.symm (Equiv.refl V)
  have reindex : ∀ K : SimpleGraph V, ∑ v : Fin 9 ↪ V, C.score (Fintype.card V) ((K.comap v).comap σ) =
      ∑ v : Fin 9 ↪ V, C.score (Fintype.card V) (K.comap v) := fun K => by
    rw [← e.sum_comp fun v => C.score (Fintype.card V) (K.comap v)]
    refine sum_congr rfl fun v _ => ?_
    rw [SimpleGraph.comap_comap]
    congr 2
  have hc : ∀ v : Fin 9 ↪ V, (G.comap v)ᶜ = Gᶜ.comap v := fun v => by
    ext a b; simp [SimpleGraph.compl_adj]
  simp only [hc, reindex]
  exact add_nonneg (C.sum_score_nonneg G valid) (C.sum_score_nonneg Gᶜ valid')

/-- **What a certificate proves.** Suppose the total for host order `n` is negative for every window with property `P`, and
the caps hold for `G` and its complement. Then a graph `G` on `n >= 9` vertices has nine vertices whose window does not
have property `P`. -/
theorem exists_window {V : Type*} [Fintype V] {n : ℕ} (hn : Fintype.card V = n) (h9 : 9 ≤ n)
    (P : SimpleGraph (Fin 9) → Prop) (neg : ∀ H, P H → C.total n H < 0) (G : SimpleGraph V)
    (valid : ∀ T ∈ C.caps, T.Valid G) (valid' : ∀ T ∈ C.caps, T.Valid Gᶜ) :
    ∃ v : Fin 9 ↪ V, ¬ P (G.comap v) := by
  subst hn
  by_contra none
  have all : ∀ v : Fin 9 ↪ V, P (G.comap v) := fun v => by_contra fun h => none ⟨v, h⟩
  have ne : Nonempty (Fin 9 ↪ V) := Function.Embedding.nonempty_of_card_le (by simpa using h9)
  exact absurd (C.sum_total_nonneg G valid valid')
    (not_le.2 (Finset.sum_neg (fun v _ => neg _ (all v)) univ_nonempty))

/-- A certificate for "at least `k`": every window without a regular induced subgraph on `k` or more vertices scores
negative, and the caps hold for the graphs without one. Then every graph on `n` vertices has one. -/
theorem hasRegGE {n k : ℕ} (h9 : 9 ≤ n) (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasRegGE H k → C.total n H < 0)
    (caps : ∀ T ∈ C.caps, ∀ G : SimpleGraph (Fin n), ¬ HasRegGE G k → T.Valid G) (G : SimpleGraph (Fin n)) :
    HasRegGE G k := by
  by_contra h
  have h' : ¬ HasRegGE Gᶜ k := fun ⟨S, c, r⟩ => h ⟨S, c, by simpa using r.compl⟩
  obtain ⟨v, hv⟩ := C.exists_window (by simp) h9 (fun H => ¬ HasRegGE H k) neg G
    (fun T hT => caps T hT G h) (fun T hT => caps T hT Gᶜ h')
  exact h ((not_not.1 hv).of_comap v)

/-- The same for "exactly `k`". -/
theorem hasReg {n k : ℕ} (h9 : 9 ≤ n) (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasReg H k → C.total n H < 0)
    (caps : ∀ T ∈ C.caps, ∀ G : SimpleGraph (Fin n), ¬ HasReg G k → T.Valid G) (G : SimpleGraph (Fin n)) :
    HasReg G k := by
  by_contra h
  have h' : ¬ HasReg Gᶜ k := fun r => h (by simpa using r.compl)
  obtain ⟨v, hv⟩ := C.exists_window (by simp) h9 (fun H => ¬ HasReg H k) neg G
    (fun T hT => caps T hT G h) (fun T hT => caps T hT Gᶜ h')
  exact h ((not_not.1 hv).of_comap v)

end Certificate

end RegularCert
