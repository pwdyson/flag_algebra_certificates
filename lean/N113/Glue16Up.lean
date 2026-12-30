import N113.Glue16

/-!
# From a graph on 16 vertices to a case

`Side35 D T cnt`: every (3,5) graph on `D` vertices is one of the first `cnt` entries of `T`. `Side44 m U u k`: every (4,4) graph on `m` vertices contains one of the first `u` entries of `U` on `k` vertices.
-/

namespace N113.Glue16

open Finset RegularCert Tree
open N46 (HoldsN)

def Side35 (D T cnt : ℕ) : Prop := ∀ H : SimpleGraph (Fin D), H.CliqueFree 3 → H.IndepSetFree 5 → ¬ HasRegGE H 6 →
  ∃ i < cnt, ∃ f : Fin D → Fin D, Function.Injective f ∧ HoldsN H f (entry9 T i)

def Side44 (m U u k : ℕ) : Prop := ∀ H : SimpleGraph (Fin m), H.CliqueFree 4 → H.IndepSetFree 4 → ¬ HasRegGE H 6 →
  ∃ j < u, ∃ f : Fin k → Fin m, Function.Injective f ∧ HoldsN H f (entry9 U j)

/-- All cases of one largest degree. -/
def All (D T cnt k U u : ℕ) : Prop := ∀ i < cnt, ∀ j < u, Case D (entry9 T i) k (entry9 U j)

theorem lt_zero {P : ℕ → Prop} : ∀ i < 0, P i := fun i h => absurd h (Nat.not_lt_zero i)
theorem lt_succ {P : ℕ → Prop} {n : ℕ} (h : ∀ i < n, P i) (x : P n) : ∀ i < n + 1, P i := fun i hi =>
  if q : i < n then h i q else by rw [show i = n by omega]; exact x

variable {G : SimpleGraph (Fin 16)} {v : Fin 16}

/-- A clique among neighbours of `v` extends by `v`. -/
theorem nbr_clique {m r : ℕ} (g : Fin m ↪ Fin 16) (gv : ∀ x, G.Adj v (g x)) (h : G.CliqueFree (r + 1)) : (G.comap g).CliqueFree r := by
  classical
  refine fun S hS => h (insert v (S.map g)) (SimpleGraph.IsNClique.insert ⟨?_, by rw [card_map]; exact hS.2⟩ ?_)
  · intro a ha b hb ne
    obtain ⟨x, hx, rfl⟩ := mem_map.1 (mem_coe.1 ha)
    obtain ⟨y, hy, rfl⟩ := mem_map.1 (mem_coe.1 hb)
    exact hS.1 hx hy fun e => ne (by rw [e])
  · intro b hb
    obtain ⟨x, -, rfl⟩ := mem_map.1 hb
    exact gv x

/-- An independent set among non-neighbours of `v` extends by `v`. -/
theorem non_indep {m r : ℕ} (g : Fin m ↪ Fin 16) (gv : ∀ x, ¬ G.Adj v (g x) ∧ g x ≠ v) (h : G.IndepSetFree (r + 1)) : (G.comap g).IndepSetFree r := by
  classical
  refine fun S hS => h (insert v (S.map g)) ⟨?_, ?_⟩
  · intro a ha b hb ne
    rcases mem_insert.1 (mem_coe.1 ha) with ea | ha' <;> rcases mem_insert.1 (mem_coe.1 hb) with eb | hb'
    · exact absurd (ea.trans eb.symm) ne
    · subst ea; obtain ⟨y, -, rfl⟩ := mem_map.1 hb'; exact (gv y).1
    · subst eb; obtain ⟨y, -, rfl⟩ := mem_map.1 ha'; exact fun q => (gv y).1 q.symm
    · obtain ⟨x, hx, rfl⟩ := mem_map.1 ha'
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hb'
      exact hS.1 hx hy fun e => ne (by rw [e])
  · rw [card_insert_of_notMem, card_map, hS.2]
    intro q
    obtain ⟨x, -, e⟩ := mem_map.1 q
    exact (gv x).2 e

theorem emb (S : Finset (Fin 16)) {m : ℕ} (h : m ≤ S.card) : ∃ g : Fin m ↪ Fin 16, ∀ x, g x ∈ S :=
  ⟨(Fin.castLEEmb h).trans (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)), fun x => (S.equivFin.symm (Fin.castLE h x)).2⟩

open scoped Classical in
theorem small (hG : Free G) {m T : ℕ} (h : Side35 m T 0) : (univ.filter (G.Adj v)).card < m := by
  by_contra! q
  obtain ⟨g, hg⟩ := emb _ q
  obtain ⟨i, hi, -⟩ := h (G.comap g) (nbr_clique g (fun x => (mem_filter.1 (hg x)).2) hG.clique) (SmallUp.indep g G hG.indep) (fun r => hG.reg (r.of_comap g))
  exact absurd hi (Nat.not_lt_zero i)

open scoped Classical in
theorem glue (hG : Free G) (mx : ∀ w, (univ.filter (G.Adj w)).card ≤ (univ.filter (G.Adj v)).card) {D m T cnt k U u : ℕ} (dv : (univ.filter (G.Adj v)).card = D)
    (hm : D + m = 15) (hA : Side35 D T cnt) (hB : Side44 m U u k) (all : All D T cnt k U u) : False := by
  obtain ⟨f, hf⟩ := emb _ dv.ge
  have fv : ∀ x, G.Adj v (f x) := fun x => (mem_filter.1 (hf x)).2
  have cW : m ≤ ((univ.filter fun w => ¬ G.Adj v w).erase v).card := by
    have mv : v ∈ univ.filter fun w => ¬ G.Adj v w := mem_filter.2 ⟨mem_univ _, G.loopless.irrefl v⟩
    rw [card_erase_of_mem mv]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 16))) (G.Adj v)
    simp only [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg⟩ := emb _ cW
  have gv : ∀ x, ¬ G.Adj v (g x) ∧ g x ≠ v := fun x => ⟨(mem_filter.1 (mem_erase.1 (hg x)).2).2, (mem_erase.1 (hg x)).1⟩
  obtain ⟨i, hi, a, ai, hA⟩ := hA (G.comap f) (nbr_clique f fv hG.clique) (SmallUp.indep f G hG.indep) (fun r => hG.reg (r.of_comap f))
  obtain ⟨j, hj, b, bi, hB⟩ := hB (G.comap g) (SmallUp.clique g G hG.clique) (non_indep g gv hG.indep) (fun r => hG.reg (r.of_comap g))
  have km : k ≤ m := by simpa using Fintype.card_le_of_injective b bi
  exact core hG dv (fun w => dv ▸ mx w) (by omega) (f := fun x => f (a x)) (f.injective.comp ai) (fun x => fv _) hA (g := fun x => g (b x)) (g.injective.comp bi) (fun x => gv _) hB (all i hi j hj)

open scoped Classical in
/-- The largest degree is not 0. -/
theorem pos (hG : Free G) (mx : ∀ w, (univ.filter (G.Adj w)).card ≤ (univ.filter (G.Adj v)).card) : (univ.filter (G.Adj v)).card ≠ 0 := by
  intro z
  obtain ⟨S, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 16))) (n := 5) (by simp)
  refine hG.indep S ⟨fun a _ b _ _ q => ?_, c⟩
  have := mx a
  rw [z, Nat.le_zero, card_eq_zero] at this
  exact absurd (mem_filter.2 ⟨mem_univ b, q⟩ : b ∈ univ.filter (G.Adj a)) (by rw [this]; exact notMem_empty b)

/-- One vertex: the set for largest degree 11. -/
theorem side1 : Side44 7 0 1 1 := fun _ _ _ _ => ⟨0, by norm_num, fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun x y h => absurd (Subsingleton.elim x y) h⟩

theorem side35 {allow : ℕ → ℕ → Bool} (ha : ∀ m d, allow m d = ((Nat.beq m 3 && Nat.beq d 2) || ((Nat.beq m 5 && Nat.beq d 0) || Nat.ble 6 m))) {D T cnt : ℕ}
    (h : ∀ H : SimpleGraph (Fin D), CovU allow 0 0 0 H D T cnt) : Side35 D T cnt := by
  intro H h1 h2 h3
  rcases h H id Function.injective_id with ⟨S, d, a, r⟩ | ⟨j, hj, -⟩ | ⟨i, hi, e, ei, -, -, he⟩
  · rw [ha, ← Bool.or_assoc] at a
    classical
    rcases Small.ge35 S d a (fun v hv => by convert r v hv) with q | q | q
    · exact absurd h1 q
    · exact absurd h2 q
    · exact absurd q h3
  · exact absurd hj (Nat.not_lt_zero j)
  · exact ⟨i, hi, e, ei, he⟩

open scoped Classical in
theorem ge44 {V : Type*} {G : SimpleGraph V} (S : Finset V) (d : ℕ) (a : ((Nat.beq S.card 4 && (Nat.beq d 0 || Nat.beq d 3)) || Nat.ble 6 S.card) = true)
    (r : ∀ v ∈ S, (S.filter (G.Adj v)).card = d) : ¬ G.CliqueFree 4 ∨ ¬ G.IndepSetFree 4 ∨ HasRegGE G 6 := by
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at a
  rcases a with ⟨a, b | b⟩ | a
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inr (.inl (Small.indep (Nat.eq_of_beq_eq_true a) r))
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inl (Small.clique (Nat.eq_of_beq_eq_true a) r)
  · exact .inr (.inr ⟨S, Nat.le_of_ble_eq_true a, d, fun v hv => by convert r v hv⟩)

theorem side44 {allow : ℕ → ℕ → Bool} (ha : ∀ m d, allow m d = ((Nat.beq m 4 && (Nat.beq d 0 || Nat.beq d 3)) || Nat.ble 6 m)) {m n U u k T : ℕ} (hn : n ≤ m)
    (h : ∀ H : SimpleGraph (Fin m), CovU allow U u k H n T 0) : Side44 m U u k := by
  intro H h1 h2 h3
  rcases h H (Fin.castLE hn) (Fin.castLE_injective hn) with ⟨S, d, a, r⟩ | ⟨j, hj, f, fi, hf⟩ | ⟨i, hi, -⟩
  · rw [ha] at a
    classical
    rcases ge44 S d a (fun v hv => by convert r v hv) with q | q | q
    · exact absurd h1 q
    · exact absurd h2 q
    · exact absurd q h3
  · exact ⟨j, hj, f, fi, hf⟩
  · exact absurd hi (Nat.not_lt_zero i)

end N113.Glue16

#print axioms N113.Glue16.glue
