import RegularCert.Defs
import Mathlib.Data.Nat.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic

/-!
# N, f, t, and what `N_{>=7} <= 90` gives

The bound itself and the Ramsey bounds are hypotheses here: this file proves only the step from them to the statements about
`f(n) - t(n)`.
-/

namespace RegularCert

/-- `N_{>=k}`: the smallest `n` such that every graph on `n` vertices has a regular induced subgraph on at least `k`
vertices. (The infimum of the empty set would be 0; by Ramsey's theorem the set is not empty.) -/
noncomputable def Nge (k : ℕ) : ℕ := sInf {n | ∀ G : SimpleGraph (Fin n), HasRegGE G k}

/-- `f(n)`: the largest `k` such that every graph on `n` vertices has a regular induced subgraph on at least `k` vertices. -/
noncomputable def f (n : ℕ) : ℕ := sSup {k | ∀ G : SimpleGraph (Fin n), HasRegGE G k}

/-- `t(n)`: the largest `k` such that every graph on `n` vertices has a clique or an independent set on `k` vertices; that
is, the largest `k` with `R(k,k) <= n`. -/
noncomputable def t (n : ℕ) : ℕ := sSup {k | ∀ G : SimpleGraph (Fin n), HasHom G k}

theorem HasHom.mono {V : Type*} {G : SimpleGraph V} {k l : ℕ} (h : HasHom G l) (kl : k ≤ l) : HasHom G k := by
  obtain ⟨S, h⟩ := h
  have hS : S.card = l := h.elim (·.card_eq) (·.card_eq)
  obtain ⟨T, hT, cT⟩ := Finset.exists_subset_card_eq (hS ▸ kl)
  refine ⟨T, h.imp (fun h => ⟨?_, cT⟩) (fun h => ⟨?_, cT⟩)⟩ <;>
    exact h.isClique.subset (by exact_mod_cast hT)

theorem HasHom.of_comap {V W : Type*} {G : SimpleGraph V} {k : ℕ} (v : W ↪ V) (h : HasHom (G.comap v) k) :
    HasHom G k := by
  obtain ⟨S, h⟩ := h
  refine ⟨S.map v, h.imp (fun h => ⟨?_, by simpa using h.card_eq⟩) (fun h => ⟨?_, by simpa using h.card_eq⟩)⟩
  · intro a ha b hb ab
    simp only [Finset.coe_map, Set.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact h.isClique hx hy fun e => ab (by rw [e])
  · intro a ha b hb ab
    simp only [Finset.coe_map, Set.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have := h.isClique hx hy fun e => ab (by rw [e])
    rw [SimpleGraph.compl_adj] at this ⊢
    exact ⟨ab, this.2⟩

theorem forall_hasRegGE_mono {m n k : ℕ} (mn : m ≤ n) (h : ∀ G : SimpleGraph (Fin m), HasRegGE G k)
    (G : SimpleGraph (Fin n)) : HasRegGE G k :=
  (h (G.comap (Fin.castLEEmb mn))).of_comap _

theorem Nge_le {n k : ℕ} (h : ∀ G : SimpleGraph (Fin n), HasRegGE G k) : Nge k ≤ n := Nat.sInf_le h

theorem le_f {n k : ℕ} (h : ∀ G : SimpleGraph (Fin n), HasRegGE G k) : k ≤ f n := by
  refine le_csSup ⟨n, fun k hk => ?_⟩ h
  obtain ⟨S, c, -⟩ := hk ⊥
  exact c.trans (by simpa using S.card_le_univ)

/-- A graph on `m >= n` vertices with no clique or independent set on `k + 1` vertices shows `t(n) <= k`. -/
theorem t_le {m n k : ℕ} (nm : n ≤ m) (G : SimpleGraph (Fin m)) (hG : ¬ HasHom G (k + 1)) : t n ≤ k := by
  refine csSup_le ⟨0, fun G => ⟨∅, .inl ⟨by simp, by simp⟩⟩⟩ fun l hl => ?_
  by_contra lt
  exact hG (((hl (G.comap (Fin.castLEEmb nm))).of_comap _).mono (by omega))

/-- `f(n) >= t(n)`: a clique and an independent set are regular. -/
theorem t_le_f (n : ℕ) : t n ≤ f n := by
  refine le_f ?_
  have ne : {k | ∀ G : SimpleGraph (Fin n), HasHom G k}.Nonempty := ⟨0, fun G => ⟨∅, .inl ⟨by simp, by simp⟩⟩⟩
  have bdd : BddAbove {k | ∀ G : SimpleGraph (Fin n), HasHom G k} := by
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨S, c, -⟩ := (hk ⊥).hasReg
    exact c ▸ by simpa using S.card_le_univ
  intro G
  obtain ⟨S, c, r⟩ := (Nat.sSup_mem ne bdd G).hasReg
  exact ⟨S, c.ge, r⟩

/-- **`f(n) - t(n) >= 2` for `90 <= n <= 101`**, from the bound 90 and a graph on 101 vertices with no clique or
independent set on six vertices (`R(6,6) >= 102`). -/
theorem two_le_f_sub_t (bound : ∀ G : SimpleGraph (Fin 90), HasRegGE G 7)
    (ramsey : ∃ G : SimpleGraph (Fin 101), ¬ HasHom G 6) {n : ℕ} (h1 : 90 ≤ n) (h2 : n ≤ 101) : t n + 2 ≤ f n := by
  obtain ⟨G, hG⟩ := ramsey
  have a := le_f (forall_hasRegGE_mono h1 bound)
  have b := t_le h2 G hG
  omega

/-- **`f(n) - t(n) >= 1` for `90 <= n <= 204`**, from the bound 90 and a graph on 204 vertices with no clique or
independent set on seven vertices (`R(7,7) >= 205`). -/
theorem one_le_f_sub_t (bound : ∀ G : SimpleGraph (Fin 90), HasRegGE G 7)
    (ramsey : ∃ G : SimpleGraph (Fin 204), ¬ HasHom G 7) {n : ℕ} (h1 : 90 ≤ n) (h2 : n ≤ 204) : t n + 1 ≤ f n := by
  obtain ⟨G, hG⟩ := ramsey
  have a := le_f (forall_hasRegGE_mono h1 bound)
  have b := t_le h2 G hG
  omega

end RegularCert
