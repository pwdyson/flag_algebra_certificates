import N113.NineFlag

/-! Every order of a flag that keeps the roots together is a product of the five transpositions. Written by `gen/ninerows.py`. -/

namespace N113.Nine

open Finset

def words : List (List (Fin 5)) := [[], [0], [1], [2], [3], [4], [0, 1], [0, 2], [0, 3], [0, 4], [1, 0], [1, 2], [1, 3], [1, 4], [2, 1], [2, 3], [2, 4], [3, 2], [3, 4], [0, 1, 0], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 2, 1], [0, 2, 3], [0, 2, 4], [0, 3, 2], [0, 3, 4], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 2, 1], [1, 2, 3], [1, 2, 4], [1, 3, 2], [1, 3, 4], [2, 1, 0], [2, 1, 3], [2, 1, 4], [2, 3, 2], [2, 3, 4], [3, 2, 1], [3, 2, 4], [0, 1, 0, 2], [0, 1, 0, 3], [0, 1, 0, 4], [0, 1, 2, 1], [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 2], [0, 1, 3, 4], [0, 2, 1, 0], [0, 2, 1, 3], [0, 2, 1, 4], [0, 2, 3, 2], [0, 2, 3, 4], [0, 3, 2, 1], [0, 3, 2, 4], [1, 0, 2, 1], [1, 0, 2, 3], [1, 0, 2, 4], [1, 0, 3, 2], [1, 0, 3, 4], [1, 2, 1, 0], [1, 2, 1, 3], [1, 2, 1, 4], [1, 2, 3, 2], [1, 2, 3, 4], [1, 3, 2, 1], [1, 3, 2, 4], [2, 1, 0, 3], [2, 1, 0, 4], [2, 1, 3, 2], [2, 1, 3, 4], [2, 3, 2, 1], [2, 3, 2, 4], [3, 2, 1, 0], [3, 2, 1, 4], [0, 1, 0, 2, 1], [0, 1, 0, 2, 3], [0, 1, 0, 2, 4], [0, 1, 0, 3, 2], [0, 1, 0, 3, 4], [0, 1, 2, 1, 0], [0, 1, 2, 1, 3], [0, 1, 2, 1, 4], [0, 1, 2, 3, 2], [0, 1, 2, 3, 4], [0, 1, 3, 2, 1], [0, 1, 3, 2, 4], [0, 2, 1, 0, 3], [0, 2, 1, 0, 4], [0, 2, 1, 3, 2], [0, 2, 1, 3, 4], [0, 2, 3, 2, 1], [0, 2, 3, 2, 4], [0, 3, 2, 1, 0], [0, 3, 2, 1, 4], [1, 0, 2, 1, 0], [1, 0, 2, 1, 3], [1, 0, 2, 1, 4], [1, 0, 2, 3, 2], [1, 0, 2, 3, 4], [1, 0, 3, 2, 1], [1, 0, 3, 2, 4], [1, 2, 1, 0, 3], [1, 2, 1, 0, 4], [1, 2, 1, 3, 2], [1, 2, 1, 3, 4], [1, 2, 3, 2, 1], [1, 2, 3, 2, 4], [1, 3, 2, 1, 0], [1, 3, 2, 1, 4], [2, 1, 0, 3, 2], [2, 1, 0, 3, 4], [2, 1, 3, 2, 1], [2, 1, 3, 2, 4], [2, 3, 2, 1, 0], [2, 3, 2, 1, 4], [3, 2, 1, 0, 4], [0, 1, 0, 2, 1, 0], [0, 1, 0, 2, 1, 3], [0, 1, 0, 2, 1, 4], [0, 1, 0, 2, 3, 2], [0, 1, 0, 2, 3, 4], [0, 1, 0, 3, 2, 1], [0, 1, 0, 3, 2, 4], [0, 1, 2, 1, 0, 3], [0, 1, 2, 1, 0, 4], [0, 1, 2, 1, 3, 2], [0, 1, 2, 1, 3, 4], [0, 1, 2, 3, 2, 1], [0, 1, 2, 3, 2, 4], [0, 1, 3, 2, 1, 0], [0, 1, 3, 2, 1, 4], [0, 2, 1, 0, 3, 2], [0, 2, 1, 0, 3, 4], [0, 2, 1, 3, 2, 1], [0, 2, 1, 3, 2, 4], [0, 2, 3, 2, 1, 0], [0, 2, 3, 2, 1, 4], [0, 3, 2, 1, 0, 4], [1, 0, 2, 1, 0, 3], [1, 0, 2, 1, 0, 4], [1, 0, 2, 1, 3, 2], [1, 0, 2, 1, 3, 4], [1, 0, 2, 3, 2, 1], [1, 0, 2, 3, 2, 4], [1, 0, 3, 2, 1, 0], [1, 0, 3, 2, 1, 4], [1, 2, 1, 0, 3, 2], [1, 2, 1, 0, 3, 4], [1, 2, 1, 3, 2, 1], [1, 2, 1, 3, 2, 4], [1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 1, 4], [1, 3, 2, 1, 0, 4], [2, 1, 0, 3, 2, 1], [2, 1, 0, 3, 2, 4], [2, 1, 3, 2, 1, 0], [2, 1, 3, 2, 1, 4], [2, 3, 2, 1, 0, 4], [0, 1, 0, 2, 1, 0, 3], [0, 1, 0, 2, 1, 0, 4], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 3, 2, 1, 0], [0, 1, 0, 3, 2, 1, 4], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 2, 1], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 1, 4], [0, 1, 3, 2, 1, 0, 4], [0, 2, 1, 0, 3, 2, 1], [0, 2, 1, 0, 3, 2, 4], [0, 2, 1, 3, 2, 1, 0], [0, 2, 1, 3, 2, 1, 4], [0, 2, 3, 2, 1, 0, 4], [1, 0, 2, 1, 0, 3, 2], [1, 0, 2, 1, 0, 3, 4], [1, 0, 2, 1, 3, 2, 1], [1, 0, 2, 1, 3, 2, 4], [1, 0, 2, 3, 2, 1, 0], [1, 0, 2, 3, 2, 1, 4], [1, 0, 3, 2, 1, 0, 4], [1, 2, 1, 0, 3, 2, 1], [1, 2, 1, 0, 3, 2, 4], [1, 2, 1, 3, 2, 1, 0], [1, 2, 1, 3, 2, 1, 4], [1, 2, 3, 2, 1, 0, 4], [2, 1, 0, 3, 2, 1, 0], [2, 1, 0, 3, 2, 1, 4], [2, 1, 3, 2, 1, 0, 4], [0, 1, 0, 2, 1, 0, 3, 2], [0, 1, 0, 2, 1, 0, 3, 4], [0, 1, 0, 2, 1, 3, 2, 1], [0, 1, 0, 2, 1, 3, 2, 4], [0, 1, 0, 2, 3, 2, 1, 0], [0, 1, 0, 2, 3, 2, 1, 4], [0, 1, 0, 3, 2, 1, 0, 4], [0, 1, 2, 1, 0, 3, 2, 1], [0, 1, 2, 1, 0, 3, 2, 4], [0, 1, 2, 1, 3, 2, 1, 0], [0, 1, 2, 1, 3, 2, 1, 4], [0, 1, 2, 3, 2, 1, 0, 4], [0, 2, 1, 0, 3, 2, 1, 0], [0, 2, 1, 0, 3, 2, 1, 4], [0, 2, 1, 3, 2, 1, 0, 4], [1, 0, 2, 1, 0, 3, 2, 1], [1, 0, 2, 1, 0, 3, 2, 4], [1, 0, 2, 1, 3, 2, 1, 0], [1, 0, 2, 1, 3, 2, 1, 4], [1, 0, 2, 3, 2, 1, 0, 4], [1, 2, 1, 0, 3, 2, 1, 0], [1, 2, 1, 0, 3, 2, 1, 4], [1, 2, 1, 3, 2, 1, 0, 4], [2, 1, 0, 3, 2, 1, 0, 4], [0, 1, 0, 2, 1, 0, 3, 2, 1], [0, 1, 0, 2, 1, 0, 3, 2, 4], [0, 1, 0, 2, 1, 3, 2, 1, 0], [0, 1, 0, 2, 1, 3, 2, 1, 4], [0, 1, 0, 2, 3, 2, 1, 0, 4], [0, 1, 2, 1, 0, 3, 2, 1, 0], [0, 1, 2, 1, 0, 3, 2, 1, 4], [0, 1, 2, 1, 3, 2, 1, 0, 4], [0, 2, 1, 0, 3, 2, 1, 0, 4], [1, 0, 2, 1, 0, 3, 2, 1, 0], [1, 0, 2, 1, 0, 3, 2, 1, 4], [1, 0, 2, 1, 3, 2, 1, 0, 4], [1, 2, 1, 0, 3, 2, 1, 0, 4], [0, 1, 0, 2, 1, 0, 3, 2, 1, 0], [0, 1, 0, 2, 1, 0, 3, 2, 1, 4], [0, 1, 0, 2, 1, 3, 2, 1, 0, 4], [0, 1, 2, 1, 0, 3, 2, 1, 0, 4], [1, 0, 2, 1, 0, 3, 2, 1, 0, 4], [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4]]

set_option maxRecDepth 100000

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4000 in
/-- Position by position: a list of all 5,040 orders needs too much memory. -/
theorem words_places : ∀ a : Fin 5, ∀ b : Fin 5, b ≠ a → ∀ c : Fin 5, c ≠ a → c ≠ b → ∀ d : Fin 5, d ≠ a → d ≠ b → d ≠ c →
    ∀ f : Fin 5, f ≠ a → f ≠ b → f ≠ c → f ≠ d → ∀ u : Fin 2, ∃ w ∈ words,
      ((w.map gen).prod 0).val = a.val ∧ ((w.map gen).prod 1).val = b.val ∧ ((w.map gen).prod 2).val = c.val ∧ ((w.map gen).prod 3).val = d.val ∧
      ((w.map gen).prod 4).val = f.val ∧ ((w.map gen).prod 5).val = 5 + u.val ∧ ((w.map gen).prod 6).val = 6 - u.val := by
  decide +kernel

theorem words_all (p : Equiv.Perm (Fin 7)) (h : ∀ i, (p i).val < 5 ↔ i.val < 5) : ∃ w ∈ words, p = (w.map gen).prod := by
  have ne : ∀ i j : Fin 7, i ≠ j → (p i).val ≠ (p j).val := fun i j hij e => hij (p.injective (Fin.ext e))
  have r : ∀ i : Fin 7, i.val < 5 → (p i).val < 5 := fun i hi => (h i).2 hi
  have t5 : ¬ (p 5).val < 5 := fun q => absurd ((h 5).1 q) (by decide)
  have t6 : ¬ (p 6).val < 5 := fun q => absurd ((h 6).1 q) (by decide)
  have n56 := ne 5 6 (by decide)
  have b5 := (p 5).isLt
  have b6 := (p 6).isLt
  obtain ⟨w, hw, e0, e1, e2, e3, e4, e5, e6⟩ := words_places ⟨p 0, r 0 (by decide)⟩ ⟨p 1, r 1 (by decide)⟩ (by simpa using ne 1 0 (by decide))
    ⟨p 2, r 2 (by decide)⟩ (by simpa using ne 2 0 (by decide)) (by simpa using ne 2 1 (by decide))
    ⟨p 3, r 3 (by decide)⟩ (by simpa using ne 3 0 (by decide)) (by simpa using ne 3 1 (by decide)) (by simpa using ne 3 2 (by decide))
    ⟨p 4, r 4 (by decide)⟩ (by simpa using ne 4 0 (by decide)) (by simpa using ne 4 1 (by decide)) (by simpa using ne 4 2 (by decide))
    (by simpa using ne 4 3 (by decide)) ⟨(p 5).val - 5, by omega⟩
  dsimp only at e0 e1 e2 e3 e4 e5 e6
  refine ⟨w, hw, Equiv.ext fun i => Fin.ext ?_⟩
  fin_cases i
  · exact e0.symm
  · exact e1.symm
  · exact e2.symm
  · exact e3.symm
  · exact e4.symm
  · change (p 5).val = ((w.map gen).prod 5).val; omega
  · change (p 6).val = ((w.map gen).prod 6).val; omega

variable {V : Type*}

/-- `e` lists the root set `R` and the tail `P`. -/
structure Lists (e : Fin 7 → V) (R P : Finset V) : Prop where
  inj : Function.Injective e
  root : ∀ x, x ∈ R ↔ ∃ i : Fin 7, i.val < 5 ∧ e i = x
  tail : ∀ x, x ∈ P ↔ ∃ i : Fin 7, ¬ i.val < 5 ∧ e i = x

/-- A function of codes that the five moves do not change is a function of the root set and the tail. -/
theorem Lists.code_eq {α : Type*} {f : ℕ → α} (inv : ∀ c < 2 ^ 21, ∀ k, f (mv k c % 2 ^ 21) = f c) (G : SimpleGraph V) {e e' : Fin 7 → V}
    {R P : Finset V} (h : Lists e R P) (h' : Lists e' R P) : f (code G e') = f (code G e) := by
  have ex : ∀ i, ∃ j, e j = e' i ∧ (j.val < 5 ↔ i.val < 5) := fun i => by
    by_cases hi : i.val < 5
    · obtain ⟨j, hj, e1⟩ := (h.root _).1 ((h'.root _).2 ⟨i, hi, rfl⟩)
      exact ⟨j, e1, by simp [hi, hj]⟩
    · obtain ⟨j, hj, e1⟩ := (h.tail _).1 ((h'.tail _).2 ⟨i, hi, rfl⟩)
      exact ⟨j, e1, by simp [hi, hj]⟩
  choose p h1 h2 using ex
  have pinj : Function.Injective p := fun a b hab => h'.inj (by rw [← h1 a, ← h1 b, hab])
  let q : Equiv.Perm (Fin 7) := Equiv.ofBijective p (Finite.injective_iff_bijective.1 pinj)
  have : e' = e ∘ q := funext fun i => (h1 i).symm
  obtain ⟨w, -, hw⟩ := words_all q h2
  rw [this, hw]
  exact order_of_inv inv G w e

end N113.Nine
