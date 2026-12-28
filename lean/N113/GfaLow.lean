import N113.GfaCls
import N113.SmallLower

/-! A graph on 12 vertices for the lower bound; written by `gen/smallfinal.sh ge44`. -/

namespace N113.Gfa

open Finset RegularCert

/-- Rows of 12 bits: bit `12 x + y` says whether `x` and `y` are adjacent. -/
def R : Nat := 5157178348152205700446360374750745339644976

def low : SimpleGraph (Fin 12) where
  Adj x y := R.testBit (12 * x + y) = true
  symm := by
    have : ∀ x y : Fin 12, R.testBit (12 * x + y) = true → R.testBit (12 * y + x) = true := by decide +kernel
    exact fun x y h => this x y h
  loopless := ⟨by
    have : ∀ x : Fin 12, ¬ R.testBit (12 * x + x) = true := by decide +kernel
    exact this⟩

set_option maxRecDepth 100000

theorem all_sets : SmallLower.okBlocks allow 12 R 4 = true := by decide +kernel

open scoped Classical in
/-- **A graph on 12 vertices without a clique of 4 vertices, an independent set of 4 vertices or a regular induced subgraph on at least six vertices.** -/
theorem lower : low.CliqueFree 4 ∧ low.IndepSetFree 4 ∧ ¬ HasRegGE low 6 := by
  have no : ∀ {S : Finset (Fin 12)}, S.Nonempty → ∀ {d : ℕ}, (∀ v ∈ S, (S.filter (low.Adj v)).card = d) → allow S.card d = false :=
    fun ne _ reg => SmallLower.no_bad (b := 4) low (fun _ _ => Iff.rfl) (by norm_num) (by norm_num) all_sets ne reg
  refine ⟨?_, ?_, fun h => ?_⟩
  · by_contra h
    obtain ⟨S, c, hd⟩ := SmallLower.of_clique (r := 3) h
    have a := no (S := S) (card_pos.1 (by omega)) (d := 3) (fun v hv => by convert hd v hv)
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

end N113.Gfa

#print axioms N113.Gfa.lower
