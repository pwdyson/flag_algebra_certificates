import N113.Coverage
import N113.CapScore
import N113.Cap

/-!
# A triangle has at most 17 common non-neighbours

`cap17_of_checks`: from the kernel checks (list of windows complete, every window negative) to the statement about graphs without a regular
induced subgraph on seven or more vertices.
-/

namespace N113

open Finset RegularCert
open N46 (HoldsN)

variable {V : Type*}

open scoped Classical in
/-- A `d`-regular set and a clique of `d + 1` vertices without edges between them are regular together. -/
theorem regular_union {G : SimpleGraph V} {T K : Finset V} {d : ℕ} (hT : ∀ v ∈ T, (T.filter (G.Adj v)).card = d)
    (hK : G.IsClique K) (cK : K.card = d + 1) (no : ∀ v ∈ T, v ∉ K ∧ ∀ s ∈ K, ¬ G.Adj v s) :
    RegularOn G (T ∪ K) ∧ (T ∪ K).card = T.card + (d + 1) := by
  have dis : Disjoint T K := disjoint_left.2 fun v hv => (no v hv).1
  refine ⟨⟨d, fun v hv => ?_⟩, by rw [card_union_of_disjoint dis, cK]⟩
  rw [filter_union]
  rcases mem_union.1 hv with h | h
  · have : K.filter (G.Adj v) = ∅ := filter_eq_empty_iff.2 fun s hs => (no v h).2 s hs
    rw [this, union_empty]; exact hT v h
  · have e1 : T.filter (G.Adj v) = ∅ := filter_eq_empty_iff.2 fun t ht a => (no t ht).2 v h a.symm
    have e2 : K.filter (G.Adj v) = K.erase v := by
      ext x
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨a, b⟩ => ⟨(G.ne_of_adj b).symm, a⟩, fun ⟨a, b⟩ => ⟨b, hK h b (Ne.symm a)⟩⟩
    rw [e1, empty_union, e2, card_erase_of_mem h, cK]; rfl

theorem reg_of_badCap {X : Type*} {G : SimpleGraph V} {S : Finset V} (hS : G.IsNClique 3 S) (f : X ↪ V) (hf : ∀ x, f x ∉ S ∧ ∀ s ∈ S, ¬ G.Adj (f x) s)
    (h : Bad allowCap (G.comap f)) : HasRegGE G 7 := by
  classical
  obtain ⟨T, d, a, r⟩ := h
  have r' : ∀ v ∈ T.map f, ((T.map f).filter (G.Adj v)).card = d := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hv
    rw [filter_map, card_map]
    exact (congrArg card (by ext; simp)).trans (r x hx)
  have join : d ≤ 2 → 7 ≤ T.card + (d + 1) → HasRegGE G 7 := fun hd c => by
    obtain ⟨K, sub, cK⟩ := exists_subset_card_eq (s := S) (n := d + 1) (by rw [hS.2]; omega)
    have u := regular_union r' (hS.1.subset (by exact_mod_cast sub)) cK fun v hv => by
      obtain ⟨x, -, rfl⟩ := mem_map.1 hv
      exact ⟨fun h => (hf x).1 (sub h), fun s hs => (hf x).2 s (sub hs)⟩
    exact ⟨_, by rw [u.2, card_map]; exact c, u.1⟩
  unfold allowCap at a
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at a
  rcases a with a | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨T.map f, by rw [card_map]; exact Nat.le_of_ble_eq_true a, d, fun v hv => by convert r' v hv⟩
  · have a := Nat.le_of_ble_eq_true a
    have b := Nat.eq_of_beq_eq_true b
    exact join (by omega) (by omega)
  · have a := Nat.le_of_ble_eq_true a
    have b := Nat.le_of_ble_eq_true b
    by_cases z : d = 0
    · exact join (by omega) (by omega)
    · exact join (by omega) (by omega)

theorem exists_S18 (H : SimpleGraph (Fin 18)) : ∃ U ∈ (univ : Finset (Fin 18)).powersetCard 8, 0 ≤ Cap.S18 H U := by
  have s4 := sum_sc_nonneg (V := Fin 18) (N := 18) (k := 4) (l := 2) (w := Cap.w18) (L := 66) (by simp) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (Cap.Ffour H)
  have s6 := sum_sc_nonneg (V := Fin 18) (N := 18) (k := 6) (l := 1) (w := Cap.w18) (L := 66) (by simp) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (Cap.Fsix H)
  by_contra! neg
  have ne : ((univ : Finset (Fin 18)).powersetCard 8).Nonempty := powersetCard_nonempty.2 (by simp)
  have := sum_neg neg ne
  unfold Cap.S18 at this
  rw [sum_add_distrib] at this
  linarith

theorem bad18 (cov : ∀ H : SimpleGraph (Fin 18), Cov allowCap false H 8 Cap.cls8 1807) (win : ∀ i < 1807, Cap.check (N46.entryAt Cap.cls8 i) = true)
    (H : SimpleGraph (Fin 18)) : Bad allowCap H := by
  obtain ⟨U, hU, pos⟩ := exists_S18 H
  have cU := (mem_powersetCard.1 hU).2
  let e : Fin 8 → Fin 18 := fun i => U.orderEmbOfFin cU i
  have ran : ∀ v, (∃ x, e x = v) ↔ v ∈ U := fun v => by
    have := U.range_orderEmbOfFin cU
    rw [← mem_coe, ← this]; rfl
  rcases cov H e (U.orderEmbOfFin cU).injective with r | ⟨i, hi, e', inj, h1, -, h2⟩ | ⟨h, -⟩
  · exact r
  · have img : univ.image e' = U := by
      ext v; rw [← ran v, ← h1 v]; simp
    have := Cap.score_neg inj h2 (win i hi)
    rw [img] at this
    exact absurd pos (not_le.2 this)
  · exact absurd h (by simp)

/-- **A triangle has at most 17 common non-neighbours**, in a graph without a regular induced subgraph on seven or more vertices. -/
theorem cap17_of_checks (cov : ∀ H : SimpleGraph (Fin 18), Cov allowCap false H 8 Cap.cls8 1807)
    (win : ∀ i < 1807, Cap.check (N46.entryAt Cap.cls8 i) = true) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (no : ¬ HasRegGE G 7) {S : Finset V}
    (hS : G.IsNClique 3 S) : (nonNbr G S).card ≤ 17 := by
  by_contra! big
  obtain ⟨T, sub, cT⟩ := exists_subset_card_eq (s := nonNbr G S) (n := 18) big
  let f : Fin 18 ↪ V := (T.equivFinOfCardEq cT).symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine no (reg_of_badCap hS f (fun x => ?_) (bad18 cov win (G.comap f)))
  exact mem_nonNbr.1 (sub ((T.equivFinOfCardEq cT).symm x).2)

end N113
