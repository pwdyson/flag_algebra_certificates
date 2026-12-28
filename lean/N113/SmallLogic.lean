import RegularCert.Defs
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# From a regular set to a clique, an independent set or a regular subgraph on six vertices

Used by the exact values of the small cases (`gen/small9.py`).
-/

namespace N113.Small

open Finset RegularCert

variable {V : Type*} {G : SimpleGraph V}

open scoped Classical in
/-- A regular set of `d + 1` vertices with degree `d` is a clique. -/
theorem clique {S : Finset V} {d : ℕ} (c : S.card = d + 1) (r : ∀ v ∈ S, (S.filter (G.Adj v)).card = d) : ¬ G.CliqueFree (d + 1) := by
  refine fun f => f S ⟨fun u hu v hv ne => ?_, c⟩
  have sub : S.filter (G.Adj u) ⊆ S.erase u := fun x hx => by
    have := mem_filter.1 hx
    exact mem_erase.2 ⟨this.2.ne', this.1⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hu, r u hu]; omega)
  have : v ∈ S.filter (G.Adj u) := by rw [eq]; exact mem_erase.2 ⟨ne.symm, hv⟩
  exact (mem_filter.1 this).2

open scoped Classical in
/-- A regular set with degree 0 is independent. -/
theorem indep {S : Finset V} {n : ℕ} (c : S.card = n) (r : ∀ v ∈ S, (S.filter (G.Adj v)).card = 0) : ¬ G.IndepSetFree n := by
  refine fun f => f S ⟨fun u hu v hv _ a => ?_, c⟩
  have : v ∈ S.filter (G.Adj u) := mem_filter.2 ⟨hv, a⟩
  rw [card_eq_zero.1 (r u hu)] at this
  exact absurd this (notMem_empty v)

open scoped Classical in
theorem ge36 (S : Finset V) (d : ℕ) (a : ((Nat.beq S.card 3 && Nat.beq d 2) || Nat.ble 6 S.card) = true) (r : ∀ v ∈ S, (S.filter (G.Adj v)).card = d) :
    ¬ G.CliqueFree 3 ∨ ¬ G.IndepSetFree 6 ∨ HasRegGE G 6 := by
  rw [Bool.or_eq_true, Bool.and_eq_true] at a
  rcases a with ⟨a, b⟩ | a
  · have a := Nat.eq_of_beq_eq_true a
    obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inl (clique a r)
  · exact .inr (.inr ⟨S, Nat.le_of_ble_eq_true a, d, fun v hv => by convert r v hv⟩)

open scoped Classical in
theorem eq36 (S : Finset V) (d : ℕ) (a : ((Nat.beq S.card 3 && Nat.beq d 2) || Nat.beq S.card 6) = true) (r : ∀ v ∈ S, (S.filter (G.Adj v)).card = d) :
    ¬ G.CliqueFree 3 ∨ ¬ G.IndepSetFree 6 ∨ HasReg G 6 := by
  rw [Bool.or_eq_true, Bool.and_eq_true] at a
  rcases a with ⟨a, b⟩ | a
  · have a := Nat.eq_of_beq_eq_true a
    obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inl (clique a r)
  · exact .inr (.inr ⟨S, Nat.eq_of_beq_eq_true a, d, fun v hv => by convert r v hv⟩)

open scoped Classical in
theorem eq44 (S : Finset V) (d : ℕ) (a : ((Nat.beq S.card 4 && (Nat.beq d 0 || Nat.beq d 3)) || Nat.beq S.card 6) = true)
    (r : ∀ v ∈ S, (S.filter (G.Adj v)).card = d) : ¬ G.CliqueFree 4 ∨ ¬ G.IndepSetFree 4 ∨ HasReg G 6 := by
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at a
  rcases a with ⟨a, b | b⟩ | a
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inr (.inl (indep (Nat.eq_of_beq_eq_true a) r))
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inl (clique (Nat.eq_of_beq_eq_true a) r)
  · exact .inr (.inr ⟨S, Nat.eq_of_beq_eq_true a, d, fun v hv => by convert r v hv⟩)

open scoped Classical in
theorem ge35 (S : Finset V) (d : ℕ) (a : ((Nat.beq S.card 3 && Nat.beq d 2) || (Nat.beq S.card 5 && Nat.beq d 0) || Nat.ble 6 S.card) = true)
    (r : ∀ v ∈ S, (S.filter (G.Adj v)).card = d) : ¬ G.CliqueFree 3 ∨ ¬ G.IndepSetFree 5 ∨ HasRegGE G 6 := by
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at a
  rcases a with (⟨a, b⟩ | ⟨a, b⟩) | a
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inl (clique (Nat.eq_of_beq_eq_true a) r)
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inr (.inl (indep (Nat.eq_of_beq_eq_true a) r))
  · exact .inr (.inr ⟨S, Nat.le_of_ble_eq_true a, d, fun v hv => by convert r v hv⟩)

open scoped Classical in
theorem eq35 (S : Finset V) (d : ℕ) (a : ((Nat.beq S.card 3 && Nat.beq d 2) || (Nat.beq S.card 5 && Nat.beq d 0) || Nat.beq S.card 6) = true)
    (r : ∀ v ∈ S, (S.filter (G.Adj v)).card = d) : ¬ G.CliqueFree 3 ∨ ¬ G.IndepSetFree 5 ∨ HasReg G 6 := by
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at a
  rcases a with (⟨a, b⟩ | ⟨a, b⟩) | a
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inl (clique (Nat.eq_of_beq_eq_true a) r)
  · obtain rfl := Nat.eq_of_beq_eq_true b
    exact .inr (.inl (indep (Nat.eq_of_beq_eq_true a) r))
  · exact .inr (.inr ⟨S, Nat.eq_of_beq_eq_true a, d, fun v hv => by convert r v hv⟩)

/-- The statement that `n` vertices are enough, for a property `P` that passes from an induced subgraph to the graph. -/
def Enough (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) : Prop := ∀ H : SimpleGraph (Fin n), P H

/-- An upper bound at `n` and a graph on `m = n - 1` vertices without the property give the exact value. -/
theorem isLeast {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} {m : ℕ} (up : Enough P (m + 1)) (X : SimpleGraph (Fin m)) (no : ¬ P X)
    (mono : ∀ {a b : ℕ} (f : Fin a ↪ Fin b) (H : SimpleGraph (Fin b)), P (H.comap f) → P H) : IsLeast {n | Enough P n} (m + 1) := by
  refine ⟨up, fun n hn => ?_⟩
  by_contra! h
  exact no (mono (Fin.castLEEmb (Nat.lt_succ_iff.1 h)) X (hn _))

end N113.Small
