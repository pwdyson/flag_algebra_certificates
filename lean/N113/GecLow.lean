import N113.GecCls
import N113.SmallLower

/-! A graph on 10 vertices for the lower bound; written by `gen/smallfinal.sh ge35`. -/

namespace N113.Gec

open Finset RegularCert

/-- Rows of 10 bits: bit `10 x + y` says whether `x` and `y` are adjacent. -/
def R : Nat := 482267757817234509783732879888

def low : SimpleGraph (Fin 10) where
  Adj x y := R.testBit (10 * x + y) = true
  symm := by
    have : ∀ x y : Fin 10, R.testBit (10 * x + y) = true → R.testBit (10 * y + x) = true := by decide +kernel
    exact fun x y h => this x y h
  loopless := ⟨by
    have : ∀ x : Fin 10, ¬ R.testBit (10 * x + x) = true := by decide +kernel
    exact this⟩

set_option maxRecDepth 100000

theorem all_sets : SmallLower.okBlocks allow 10 R 1 = true := by decide +kernel

open scoped Classical in
/-- **A graph on 10 vertices without a clique of 3 vertices, an independent set of 5 vertices or a regular induced subgraph on at least six vertices.** -/
theorem lower : low.CliqueFree 3 ∧ low.IndepSetFree 5 ∧ ¬ HasRegGE low 6 := by
  have no : ∀ {S : Finset (Fin 10)}, S.Nonempty → ∀ {d : ℕ}, (∀ v ∈ S, (S.filter (low.Adj v)).card = d) → allow S.card d = false :=
    fun ne _ reg => SmallLower.no_bad (b := 1) low (fun _ _ => Iff.rfl) (by norm_num) (by norm_num) all_sets ne reg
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

end N113.Gec

#print axioms N113.Gec.lower
