import RegularCert.Certificate

/-!
# Local terms and the degree line

The two other kinds of line, used by the certificates for six vertices (METHOD.md, "Encoding"): the local terms of
pool 2 (and, applied to the complement, the second local pool `poolc`), and `deg a b L`. Pool 3 is zero in every
certificate and is left out.
-/

namespace RegularCert

open Finset
open scoped Classical

/-! ## Local terms -/

/-- A single index set: `u A` is equally often each `k`-set. -/
theorem sum_embedding_single {ι X : Type*} [Fintype ι] [Fintype X] {k : ℕ} (A : Finset ι) (hA : A.card = k)
    (F : Finset X → ℤ) :
    ((Fintype.card X).choose k : ℤ) * ∑ u : ι ↪ X, F (A.map u) =
      Fintype.card (ι ↪ X) * ∑ S ∈ powersetCard k (univ : Finset X), F S := by
  have h := sum_embedding (X := X) A A hA hA (by simpa using hA) fun p => F p.1
  rw [card_pairs k k le_rfl] at h
  simp only [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, mul_one] at h
  rw [h]
  congr 1
  refine sum_nbij' (fun p => p.1) (fun S => (S, S)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simpa [mem_powersetCard] using (mem_pairs.1 hp).1
  · intro S hS; have := (mem_powersetCard.1 hS).2; exact mem_pairs.2 ⟨this, this, by simpa using this⟩
  · rintro ⟨S, S'⟩ hp
    obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hp
    simp only at h1 h2 h3
    have e1 : S ∩ S' = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : S ∩ S' = S' := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact Prod.ext rfl (e1.symm.trans e2)
  · intro S _; rfl
  · intro p _; rfl

/-- A weight for every graph on `k` vertices, `k = 0, 1, ..`, that does not depend on the labelling: `w[type]`. -/
structure LocalTerm where
  w : (k : ℕ) → SimpleGraph (Fin k) → ℤ
  symm : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)) (H : SimpleGraph (Fin k)), w k (H.comap σ) = w k H

namespace LocalTerm

variable (T : LocalTerm)

/-- The weight of a vertex set `A` of `G`: the weight of the type of the graph that `A` induces. -/
noncomputable def wt {V : Type*} (G : SimpleGraph V) (A : Finset V) : ℤ :=
  T.w A.card (G.comap fun i => (A.equivFin.symm i : V))

theorem wt_map_univ {V : Type*} (G : SimpleGraph V) {k : ℕ} (t : Fin k ↪ V) :
    T.wt G (univ.map t) = T.w k (G.comap t) := by
  have key : ∀ (m : ℕ) (_ : m = k) (t' : Fin m ↪ V), univ.map t' = univ.map t →
      T.w m (G.comap t') = T.w k (G.comap t) := by
    rintro m rfl t' h
    obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq t' t h
    rw [← T.symm _ σ, SimpleGraph.comap_comap]
    congr 2
    exact funext hσ
  let A := univ.map t
  refine key A.card (by simp [A]) (A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)) ?_
  ext x
  simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨a, -, ha⟩ := mem_map.1 (A.equivFin.symm i).2
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨A.equivFin ⟨x, mem_map.2 ⟨a, mem_univ _, ha⟩⟩, by simp⟩

/-- The weight of a set can be computed in any induced copy that contains it. -/
theorem wt_map {V W : Type*} (G : SimpleGraph V) (e : W ↪ V) (A : Finset W) :
    T.wt G (A.map e) = T.wt (G.comap e) A := by
  have h : A = univ.map (A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)) := by
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.subtype_apply]
    exact ⟨fun hx => ⟨A.equivFin ⟨x, hx⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (A.equivFin.symm i).2⟩
  rw [h, map_map, wt_map_univ, wt_map_univ, SimpleGraph.comap_comap]
  rfl

/-- The local sum over the subsets of `C` with at most six vertices (the empty set once). -/
noncomputable def localSum {V : Type*} (G : SimpleGraph V) (C : Finset V) : ℤ :=
  ∑ A ∈ C.powerset.filter (fun A => A.card ≤ 6), T.wt G A

theorem localSum_map {V W : Type*} (G : SimpleGraph V) (e : W ↪ V) (C : Finset W) :
    T.localSum G (C.map e) = T.localSum (G.comap e) C := by
  unfold localSum
  symm
  refine sum_bij (fun A _ => A.map e) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powerset, card_map] at hA ⊢
    exact ⟨map_subset_map.2 hA.1, hA.2⟩
  · intro A _ B _ h; exact map_injective e h
  · intro B hB
    simp only [mem_filter, mem_powerset] at hB
    obtain ⟨A, hA, rfl⟩ := subset_map_iff.1 hB.1
    exact ⟨A, by simpa using ⟨hA, by simpa using hB.2⟩, rfl⟩
  · intro A _; exact (T.wt_map G e A).symm

/-- The common neighbours of `a` and `b`. -/
noncomputable def common {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) : Finset V :=
  univ.filter fun x => G.Adj a x ∧ G.Adj b x

/-- What a local term assumes of a host graph `G`: for any two non-adjacent vertices, the local sum over their common
neighbours is `>= 0`. -/
def Valid {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ a b, a ≠ b → ¬ G.Adj a b → 0 ≤ T.localSum G (common G a b)

/-- `A_k`: the `k` places after the two roots (`k <= 6`). -/
def pos (k : ℕ) (i : Fin k) : Fin 9 := ⟨min (2 + i) 8, by omega⟩

/-- The value of the local terms on one ordered sample, for a host graph on `n` vertices. -/
noncomputable def score (n : ℕ) (H : SimpleGraph (Fin 9)) : ℤ :=
  if H.Adj 0 1 then 0 else
    ∑ k ∈ range 7, if ∀ i, H.Adj 0 (pos k i) ∧ H.Adj 1 (pos k i) then
      ((n - 2).choose k : ℤ) * T.w k (H.comap (pos k)) else 0

/-- **The local terms have nonnegative sum over all ordered samples of a graph for which they are valid.** -/
theorem sum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (valid : T.Valid G) :
    0 ≤ ∑ v : Fin 9 ↪ V, T.score (Fintype.card V) (G.comap v) := by
  rw [sum_split (r := 2) (by omega)]
  refine Finset.sum_nonneg fun ρ _ => ?_
  have left0 : ∀ (u : Fin (9 - 2) ↪ ↥(Set.range ρ)ᶜ), (splitSample V 2 (by omega)).symm ⟨ρ, u⟩ 0 = ρ 0 :=
    fun u => splitSample_symm_left (by omega) ρ u 0
  have left1 : ∀ (u : Fin (9 - 2) ↪ ↥(Set.range ρ)ᶜ), (splitSample V 2 (by omega)).symm ⟨ρ, u⟩ 1 = ρ 1 :=
    fun u => splitSample_symm_left (by omega) ρ u 1
  by_cases adj : G.Adj (ρ 0) (ρ 1)
  · refine le_of_eq (Finset.sum_eq_zero fun u _ => ?_).symm
    rw [score, if_pos]
    rw [SimpleGraph.comap_adj, left0, left1]; exact adj
  let val : ↥(Set.range ρ)ᶜ ↪ V := Function.Embedding.subtype _
  let F : Finset ↥(Set.range ρ)ᶜ → ℤ := fun S =>
    if ∀ x ∈ S, G.Adj (ρ 0) x ∧ G.Adj (ρ 1) x then T.wt G (S.map val) else 0
  have right : ∀ (u : Fin (9 - 2) ↪ ↥(Set.range ρ)ᶜ) (k : ℕ) (hk : k ≤ 9 - 2) (_ : k < 7) (i : Fin k),
      (splitSample V 2 (by omega)).symm ⟨ρ, u⟩ (pos k i) = u (Fin.castLEEmb hk i) := fun u k hk h7 i => by
    rw [← splitSample_symm_right (by omega) ρ u (Fin.castLEEmb hk i)]
    congr 1
    ext
    simp only [pos, Fin.castLEEmb_apply, Fin.val_castLE]
    omega
  have eq : ∀ u : Fin (9 - 2) ↪ ↥(Set.range ρ)ᶜ,
      T.score (Fintype.card V) (G.comap ((splitSample V 2 (by omega)).symm ⟨ρ, u⟩)) =
        ∑ k ∈ range 7, ((Fintype.card ↥(Set.range ρ)ᶜ).choose k : ℤ) *
          (if hk : k ≤ 9 - 2 then F ((univ.map (Fin.castLEEmb hk)).map u) else 0) := fun u => by
    rw [score, if_neg (by rw [SimpleGraph.comap_adj, left0, left1]; exact adj)]
    refine sum_congr rfl fun k hk => ?_
    have h7 : k < 7 := mem_range.1 hk
    have h72 : k ≤ 9 - 2 := by omega
    rw [dif_pos h72, card_rest]
    have cond : (∀ i, (G.comap ((splitSample V 2 (by omega)).symm ⟨ρ, u⟩)).Adj 0 (pos k i) ∧
        (G.comap ((splitSample V 2 (by omega)).symm ⟨ρ, u⟩)).Adj 1 (pos k i)) ↔
        ∀ x ∈ (univ.map (Fin.castLEEmb h72)).map u, G.Adj (ρ 0) x ∧ G.Adj (ρ 1) x := by
      simp only [SimpleGraph.comap_adj, left0, left1, right u k h72 h7, mem_map, mem_univ, true_and,
        exists_exists_eq_and, forall_exists_index, forall_apply_eq_imp_iff]
    simp only [F, cond, mul_ite, mul_zero]
    refine if_congr Iff.rfl ?_ rfl
    rw [map_map, map_map, wt_map_univ, SimpleGraph.comap_comap]
    congr 3
    exact funext fun i => right u k h72 h7 i
  simp only [eq]
  rw [sum_comm]
  have single : ∀ k ∈ range 7, ∑ u : Fin (9 - 2) ↪ ↥(Set.range ρ)ᶜ,
      ((Fintype.card ↥(Set.range ρ)ᶜ).choose k : ℤ) *
        (if hk : k ≤ 9 - 2 then F ((univ.map (Fin.castLEEmb hk)).map u) else 0) =
      Fintype.card (Fin (9 - 2) ↪ ↥(Set.range ρ)ᶜ) * ∑ S ∈ powersetCard k univ, F S := fun k hk => by
    have h72 : k ≤ 9 - 2 := by have := mem_range.1 hk; omega
    simp only [dif_pos h72]
    rw [← mul_sum]
    exact sum_embedding_single _ (by simp) F
  rw [sum_congr rfl single, ← mul_sum]
  refine mul_nonneg (by positivity) ?_
  have all : ∑ k ∈ range 7, ∑ S ∈ powersetCard k univ, F S = T.localSum G (common G (ρ 0) (ρ 1)) := by
    have h1 : ∑ k ∈ range 7, ∑ S ∈ powersetCard k univ, F S =
        ∑ S ∈ univ.filter (fun S : Finset ↥(Set.range ρ)ᶜ => S.card < 7), F S := by
      rw [← sum_fiberwise_of_maps_to (s := univ.filter fun S : Finset ↥(Set.range ρ)ᶜ => S.card < 7)
        (t := range 7) (g := card) (fun S hS => by simpa using hS)]
      refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [mem_powersetCard, subset_univ, true_and, mem_filter, mem_univ]
      have := mem_range.1 hk
      omega
    rw [h1, ← sum_filter, localSum]
    refine sum_bij (fun S _ => S.map val) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_univ, true_and, mem_powerset, card_map] at hS ⊢
      refine ⟨fun x hx => ?_, by omega⟩
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      exact mem_filter.2 ⟨mem_univ _, hS.2 y hy⟩
    · intro A _ B _ h; exact map_injective val h
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB
      have hB' : ∀ x ∈ B, G.Adj (ρ 0) x ∧ G.Adj (ρ 1) x := fun x hx => (mem_filter.1 (hB.1 hx)).2
      have out : ∀ x ∈ B, x ∈ (Set.range ρ)ᶜ := by
        rintro x hx ⟨i, rfl⟩
        have := hB' _ hx
        fin_cases i
        · exact G.loopless.irrefl _ this.1
        · exact G.loopless.irrefl _ this.2
      refine ⟨B.subtype (· ∈ (Set.range ρ)ᶜ), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, mem_subtype]
        refine ⟨?_, fun x hx => hB' x hx⟩
        rw [card_subtype, filter_true_of_mem out]; omega
      · exact subtype_map_of_mem out
    · intro S _; rfl
  rw [all]
  exact valid _ _ (fun h => by simpa using ρ.injective h) adj

end LocalTerm

/-! ## The degree line -/

/-- A line `deg a b L`. -/
structure DegTerm where
  a : ℕ
  b : ℕ
  L : ℕ

namespace DegTerm

variable (T : DegTerm)

/-- Every degree of `G` lies in `[a, b]`. -/
def Valid {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ x, T.a ≤ (univ.filter (G.Adj x)).card ∧ (univ.filter (G.Adj x)).card ≤ T.b

/-- The value of the degree line on one ordered sample, for a host graph on `n` vertices. -/
noncomputable def score (n : ℕ) (H : SimpleGraph (Fin 9)) : ℤ :=
  T.L * (((T.a : ℤ) + T.b - 1) * (n - 1) * (if H.Adj 0 1 then 1 else 0)
    - ((n : ℤ) - 1) * (n - 2) * ((if H.Adj 0 1 then 1 else 0) * (if H.Adj 0 2 then 1 else 0)) - T.a * T.b)

/-- Sums over ordered triples of distinct vertices. -/
theorem sum_triples {V : Type*} [Fintype V] (g : V → V → V → ℤ) :
    ∑ ρ : Fin 3 ↪ V, g (ρ 0) (ρ 1) (ρ 2) =
      ∑ x, ∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y, g x y z := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun ρ _ => ⟨⟨ρ 0, ρ 1⟩, ρ 2⟩) ?_ ?_ ?_ ?_
  · intro ρ _
    simp [ρ.injective.eq_iff]
  · intro ρ _ ρ' _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    ext i; fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · rintro ⟨⟨x, y⟩, z⟩ h
    simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨![x, y, z], ?_⟩, mem_univ _, rfl⟩
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all
  · intro ρ _; rfl

/-- **The degree line has nonnegative sum over all ordered samples of a graph with all degrees in `[a, b]`.** -/
theorem sum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (valid : T.Valid G) :
    0 ≤ ∑ v : Fin 9 ↪ V, T.score (Fintype.card V) (G.comap v) := by
  by_cases h9 : IsEmpty (Fin 9 ↪ V)
  · simp
  have n9 : 9 ≤ Fintype.card V := by
    obtain ⟨u⟩ := not_isEmpty_iff.1 h9; simpa using Fintype.card_le_of_embedding u
  rw [sum_split (r := 3) (by omega)]
  let I : V → V → ℤ := fun x y => if G.Adj x y then 1 else 0
  let n : ℤ := Fintype.card V
  let g : V → V → V → ℤ := fun x y z =>
    T.L * (((T.a : ℤ) + T.b - 1) * (n - 1) * I x y - (n - 1) * (n - 2) * (I x y * I x z) - T.a * T.b)
  have eq : ∀ (ρ : Fin 3 ↪ V) (u : Fin (9 - 3) ↪ ↥(Set.range ρ)ᶜ),
      T.score (Fintype.card V) (G.comap ((splitSample V 3 (by omega)).symm ⟨ρ, u⟩)) = g (ρ 0) (ρ 1) (ρ 2) := by
    intro ρ u
    have e0 : (splitSample V 3 (by omega)).symm ⟨ρ, u⟩ 0 = ρ 0 := splitSample_symm_left (by omega) ρ u 0
    have e1 : (splitSample V 3 (by omega)).symm ⟨ρ, u⟩ 1 = ρ 1 := splitSample_symm_left (by omega) ρ u 1
    have e2 : (splitSample V 3 (by omega)).symm ⟨ρ, u⟩ 2 = ρ 2 := splitSample_symm_left (by omega) ρ u 2
    simp only [score, SimpleGraph.comap_adj, e0, e1, e2, g, I, n]
  have cnt : ∀ ρ : Fin 3 ↪ V, Fintype.card (Fin (9 - 3) ↪ ↥(Set.range ρ)ᶜ) =
      (Fintype.card V - 3).descFactorial (9 - 3) := fun ρ => by
    rw [Fintype.card_embedding_eq, card_rest, Fintype.card_fin]
  simp only [eq, sum_const, card_univ, cnt, nsmul_eq_mul]
  rw [← mul_sum, sum_triples g]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
  let d : ℤ := (univ.filter (G.Adj x)).card
  have self : I x x = 0 := by simp [I]
  have deg : ∑ y, I x y = d := by simp [I, d, sum_boole]
  have sq : ∀ y, I x y * I x y = I x y := fun y => by by_cases h : G.Adj x y <;> simp [I, h]
  have c1 : ((univ.erase x).card : ℤ) = n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]; simp only [n]; omega
  have c2 : ∀ y ∈ univ.erase x, (((univ.erase x).erase y).card : ℤ) = n - 2 := fun y hy => by
    rw [card_erase_of_mem hy, card_erase_of_mem (mem_univ _), card_univ]; simp only [n]; omega
  have deg1 : ∑ y ∈ univ.erase x, I x y = d := by rw [sum_erase _ self, deg]
  have inner : ∀ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y, g x y z =
      T.L * ((n - 2) * (((T.a : ℤ) + T.b - 1) * (n - 1) * I x y - T.a * T.b)
        - (n - 1) * (n - 2) * (I x y * d - I x y)) := fun y hy => by
    have s : ∑ z ∈ (univ.erase x).erase y, I x z = d - I x y := by
      rw [← deg1, ← add_sum_erase _ _ hy]; ring
    simp only [g, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, c2 y hy, s]
    linear_combination (T.L : ℤ) * (n - 1) * (n - 2) * sq y
  rw [sum_congr rfl inner]
  have : ∑ y ∈ univ.erase x, (T.L : ℤ) * ((n - 2) * (((T.a : ℤ) + T.b - 1) * (n - 1) * I x y - T.a * T.b)
        - (n - 1) * (n - 2) * (I x y * d - I x y)) =
      T.L * ((n - 1) * (n - 2) * ((d - T.a) * (T.b - d))) := by
    simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, c1, ← sum_mul, deg1]
    ring
  rw [this]
  have h1 : (0 : ℤ) ≤ d - T.a := by have := (valid x).1; simp only [d]; omega
  have h2 : (0 : ℤ) ≤ T.b - d := by have := (valid x).2; simp only [d]; omega
  have h3 : (0 : ℤ) ≤ n - 1 := by simp only [n]; omega
  have h4 : (0 : ℤ) ≤ n - 2 := by simp only [n]; omega
  positivity

/-- With `a + b = n - 1` the complement has its degrees in the same range. -/
theorem Valid.compl {V : Type*} [Fintype V] {G : SimpleGraph V} (hab : T.a + T.b + 1 = Fintype.card V)
    (valid : T.Valid G) : T.Valid Gᶜ := by
  intro x
  have s : univ.filter (G.Adj x) ⊆ univ.erase x := fun y hy =>
    mem_erase.2 ⟨(G.ne_of_adj (mem_filter.1 hy).2).symm, mem_univ _⟩
  have e : (univ.filter (Gᶜ.Adj x)).card = Fintype.card V - 1 - (univ.filter (G.Adj x)).card := by
    rw [← card_univ, ← card_erase_of_mem (mem_univ x), ← card_sdiff_of_subset s]
    congr 1
    ext y; simp [SimpleGraph.compl_adj, eq_comm]
  have := valid x
  have key : T.a ≤ (univ.filter (Gᶜ.Adj x)).card ∧ (univ.filter (Gᶜ.Adj x)).card ≤ T.b := by omega
  convert key

end DegTerm

end RegularCert
