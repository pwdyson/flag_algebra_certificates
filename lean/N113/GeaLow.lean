import N113.GeaCls
import N113.SmallLower

/-! A graph on 13 vertices for the lower bound; written by `gen/smallfinal.sh ge36`. -/

namespace N113.Gea

open Finset RegularCert

/-- Rows of 13 bits: bit `13 x + y` says whether `x` and `y` are adjacent. -/
def R : Nat := 285413172735298782963774312875820926915654845506562

def low : SimpleGraph (Fin 13) where
  Adj x y := R.testBit (13 * x + y) = true
  symm := by
    have : ∀ x y : Fin 13, R.testBit (13 * x + y) = true → R.testBit (13 * y + x) = true := by decide +kernel
    exact fun x y h => this x y h
  loopless := ⟨by
    have : ∀ x : Fin 13, ¬ R.testBit (13 * x + x) = true := by decide +kernel
    exact this⟩

set_option maxRecDepth 100000

theorem all_sets : SmallLower.okBlocks allow 13 R 8 = true := by decide +kernel

open scoped Classical in
/-- **A graph on 13 vertices without a clique of 3 vertices, an independent set of 6 vertices or a regular induced subgraph on at least six vertices.** -/
theorem lower : low.CliqueFree 3 ∧ low.IndepSetFree 6 ∧ ¬ HasRegGE low 6 := by
  have no : ∀ {S : Finset (Fin 13)}, S.Nonempty → ∀ {d : ℕ}, (∀ v ∈ S, (S.filter (low.Adj v)).card = d) → allow S.card d = false :=
    fun ne _ reg => SmallLower.no_bad (b := 8) low (fun _ _ => Iff.rfl) (by norm_num) (by norm_num) all_sets ne reg
  refine ⟨?_, ?_, fun h => ?_⟩
  · by_contra h
    obtain ⟨S, c, hd⟩ := SmallLower.of_clique (r := 2) h
    have a := no (S := S) (card_pos.1 (by omega)) (d := 2) (fun v hv => by convert hd v hv)
    simp [allow, c] at a
  · by_contra h
    obtain ⟨S, c, hd⟩ := SmallLower.of_indep h
    have a := no (S := S) (card_pos.1 (by omega)) (d := 0) (fun v hv => by convert hd v hv)
    simp [allow, c] at a
  · obtain ⟨S, c, d, hd⟩ := h
    have a := no (S := S) (card_pos.1 (by omega)) (d := d) (fun v hv => by convert hd v hv)
    have a2 := (Bool.or_eq_false_iff.1 a).2
    rw [Nat.ble_eq_true_of_le c] at a2
    exact absurd a2 (by simp)

end N113.Gea

#print axioms N113.Gea.lower
