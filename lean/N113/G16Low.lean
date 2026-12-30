import N113.G16Cls
import N113.SmallLower

/-! A graph on 15 vertices for the lower bound; written by `gen/smallfinal.sh ge45`. -/

namespace N113.G16

open Finset RegularCert

/-- Rows of 15 bits: bit `15 x + y` says whether `x` and `y` are adjacent. -/
def R : Nat := 24112601225648232829530732229052005843911212639977529992049060236416

def low : SimpleGraph (Fin 15) where
  Adj x y := R.testBit (15 * x + y) = true
  symm := by
    have : ∀ x y : Fin 15, R.testBit (15 * x + y) = true → R.testBit (15 * y + x) = true := by decide +kernel
    exact fun x y h => this x y h
  loopless := ⟨by
    have : ∀ x : Fin 15, ¬ R.testBit (15 * x + x) = true := by decide +kernel
    exact this⟩

set_option maxRecDepth 100000

theorem next {b : ℕ} (h : SmallLower.okFrom allow 15 R (Nat.mul 1024 b) 1024 = true) (h' : SmallLower.okBlocks allow 15 R b = true) : SmallLower.okBlocks allow 15 R (b + 1) = true := by
  rw [SmallLower.okBlocks, h, h']; rfl
theorem upto0 : SmallLower.okBlocks allow 15 R 0 = true := rfl
theorem part0 : SmallLower.okFrom allow 15 R (Nat.mul 1024 0) 1024 = true := by decide +kernel
theorem upto1 : SmallLower.okBlocks allow 15 R 1 = true := next part0 upto0
theorem part1 : SmallLower.okFrom allow 15 R (Nat.mul 1024 1) 1024 = true := by decide +kernel
theorem upto2 : SmallLower.okBlocks allow 15 R 2 = true := next part1 upto1
theorem part2 : SmallLower.okFrom allow 15 R (Nat.mul 1024 2) 1024 = true := by decide +kernel
theorem upto3 : SmallLower.okBlocks allow 15 R 3 = true := next part2 upto2
theorem part3 : SmallLower.okFrom allow 15 R (Nat.mul 1024 3) 1024 = true := by decide +kernel
theorem upto4 : SmallLower.okBlocks allow 15 R 4 = true := next part3 upto3
theorem part4 : SmallLower.okFrom allow 15 R (Nat.mul 1024 4) 1024 = true := by decide +kernel
theorem upto5 : SmallLower.okBlocks allow 15 R 5 = true := next part4 upto4
theorem part5 : SmallLower.okFrom allow 15 R (Nat.mul 1024 5) 1024 = true := by decide +kernel
theorem upto6 : SmallLower.okBlocks allow 15 R 6 = true := next part5 upto5
theorem part6 : SmallLower.okFrom allow 15 R (Nat.mul 1024 6) 1024 = true := by decide +kernel
theorem upto7 : SmallLower.okBlocks allow 15 R 7 = true := next part6 upto6
theorem part7 : SmallLower.okFrom allow 15 R (Nat.mul 1024 7) 1024 = true := by decide +kernel
theorem upto8 : SmallLower.okBlocks allow 15 R 8 = true := next part7 upto7
theorem part8 : SmallLower.okFrom allow 15 R (Nat.mul 1024 8) 1024 = true := by decide +kernel
theorem upto9 : SmallLower.okBlocks allow 15 R 9 = true := next part8 upto8
theorem part9 : SmallLower.okFrom allow 15 R (Nat.mul 1024 9) 1024 = true := by decide +kernel
theorem upto10 : SmallLower.okBlocks allow 15 R 10 = true := next part9 upto9
theorem part10 : SmallLower.okFrom allow 15 R (Nat.mul 1024 10) 1024 = true := by decide +kernel
theorem upto11 : SmallLower.okBlocks allow 15 R 11 = true := next part10 upto10
theorem part11 : SmallLower.okFrom allow 15 R (Nat.mul 1024 11) 1024 = true := by decide +kernel
theorem upto12 : SmallLower.okBlocks allow 15 R 12 = true := next part11 upto11
theorem part12 : SmallLower.okFrom allow 15 R (Nat.mul 1024 12) 1024 = true := by decide +kernel
theorem upto13 : SmallLower.okBlocks allow 15 R 13 = true := next part12 upto12
theorem part13 : SmallLower.okFrom allow 15 R (Nat.mul 1024 13) 1024 = true := by decide +kernel
theorem upto14 : SmallLower.okBlocks allow 15 R 14 = true := next part13 upto13
theorem part14 : SmallLower.okFrom allow 15 R (Nat.mul 1024 14) 1024 = true := by decide +kernel
theorem upto15 : SmallLower.okBlocks allow 15 R 15 = true := next part14 upto14
theorem part15 : SmallLower.okFrom allow 15 R (Nat.mul 1024 15) 1024 = true := by decide +kernel
theorem upto16 : SmallLower.okBlocks allow 15 R 16 = true := next part15 upto15
theorem part16 : SmallLower.okFrom allow 15 R (Nat.mul 1024 16) 1024 = true := by decide +kernel
theorem upto17 : SmallLower.okBlocks allow 15 R 17 = true := next part16 upto16
theorem part17 : SmallLower.okFrom allow 15 R (Nat.mul 1024 17) 1024 = true := by decide +kernel
theorem upto18 : SmallLower.okBlocks allow 15 R 18 = true := next part17 upto17
theorem part18 : SmallLower.okFrom allow 15 R (Nat.mul 1024 18) 1024 = true := by decide +kernel
theorem upto19 : SmallLower.okBlocks allow 15 R 19 = true := next part18 upto18
theorem part19 : SmallLower.okFrom allow 15 R (Nat.mul 1024 19) 1024 = true := by decide +kernel
theorem upto20 : SmallLower.okBlocks allow 15 R 20 = true := next part19 upto19
theorem part20 : SmallLower.okFrom allow 15 R (Nat.mul 1024 20) 1024 = true := by decide +kernel
theorem upto21 : SmallLower.okBlocks allow 15 R 21 = true := next part20 upto20
theorem part21 : SmallLower.okFrom allow 15 R (Nat.mul 1024 21) 1024 = true := by decide +kernel
theorem upto22 : SmallLower.okBlocks allow 15 R 22 = true := next part21 upto21
theorem part22 : SmallLower.okFrom allow 15 R (Nat.mul 1024 22) 1024 = true := by decide +kernel
theorem upto23 : SmallLower.okBlocks allow 15 R 23 = true := next part22 upto22
theorem part23 : SmallLower.okFrom allow 15 R (Nat.mul 1024 23) 1024 = true := by decide +kernel
theorem upto24 : SmallLower.okBlocks allow 15 R 24 = true := next part23 upto23
theorem part24 : SmallLower.okFrom allow 15 R (Nat.mul 1024 24) 1024 = true := by decide +kernel
theorem upto25 : SmallLower.okBlocks allow 15 R 25 = true := next part24 upto24
theorem part25 : SmallLower.okFrom allow 15 R (Nat.mul 1024 25) 1024 = true := by decide +kernel
theorem upto26 : SmallLower.okBlocks allow 15 R 26 = true := next part25 upto25
theorem part26 : SmallLower.okFrom allow 15 R (Nat.mul 1024 26) 1024 = true := by decide +kernel
theorem upto27 : SmallLower.okBlocks allow 15 R 27 = true := next part26 upto26
theorem part27 : SmallLower.okFrom allow 15 R (Nat.mul 1024 27) 1024 = true := by decide +kernel
theorem upto28 : SmallLower.okBlocks allow 15 R 28 = true := next part27 upto27
theorem part28 : SmallLower.okFrom allow 15 R (Nat.mul 1024 28) 1024 = true := by decide +kernel
theorem upto29 : SmallLower.okBlocks allow 15 R 29 = true := next part28 upto28
theorem part29 : SmallLower.okFrom allow 15 R (Nat.mul 1024 29) 1024 = true := by decide +kernel
theorem upto30 : SmallLower.okBlocks allow 15 R 30 = true := next part29 upto29
theorem part30 : SmallLower.okFrom allow 15 R (Nat.mul 1024 30) 1024 = true := by decide +kernel
theorem upto31 : SmallLower.okBlocks allow 15 R 31 = true := next part30 upto30
theorem part31 : SmallLower.okFrom allow 15 R (Nat.mul 1024 31) 1024 = true := by decide +kernel
theorem upto32 : SmallLower.okBlocks allow 15 R 32 = true := next part31 upto31
theorem all_sets : SmallLower.okBlocks allow 15 R 32 = true := upto32

open scoped Classical in
/-- **A graph on 15 vertices without a clique of 4 vertices, an independent set of 5 vertices or a regular induced subgraph on at least six vertices.** -/
theorem lower : low.CliqueFree 4 ∧ low.IndepSetFree 5 ∧ ¬ HasRegGE low 6 := by
  have no : ∀ {S : Finset (Fin 15)}, S.Nonempty → ∀ {d : ℕ}, (∀ v ∈ S, (S.filter (low.Adj v)).card = d) → allow S.card d = false :=
    fun ne _ reg => SmallLower.no_bad (b := 32) low (fun _ _ => Iff.rfl) (by norm_num) (by norm_num) all_sets ne reg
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

end N113.G16

#print axioms N113.G16.lower
