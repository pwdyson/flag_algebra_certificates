#!/bin/bash
# smallfinal.sh NAME FAMILY HOST R_ S_ REG BIG NUMBER OUTDIR -- <NAME>Low.lean (graph on HOST-1 vertices, NUMBER = its rows) and <NAME>Final.lean (the exact value) of a case of small9.py
X=$1; f=$2; H=$3; r=$4; s=$5; REG=$6; B=$7; N=$8; O=$9; n=$((H-1)); r1=$((r-1))
if [ $REG = HasRegGE ]; then W="at least"; SIX='obtain ⟨S, c, d, hd⟩ := h
    have a := no (S := S) (card_pos.1 (by omega)) (d := d) (fun v hv => by convert hd v hv)
    have a2 := (Bool.or_eq_false_iff.1 a).2
    rw [Nat.ble_eq_true_of_le c] at a2
    exact absurd a2 (by simp)'; else W="exactly"; SIX='obtain ⟨S, c, d, hd⟩ := h
    have a := no (S := S) (card_pos.1 (by omega)) (d := d) (fun v hv => by convert hd v hv)
    simp [allow, c] at a'; fi
if [ $B -le 8 ]; then ALL="theorem all_sets : SmallLower.okBlocks allow $n R $B = true := by decide +kernel"; else      # one proof for all 2^17 sets needed more than 6 GB: one for every 1,024 sets
  ALL="theorem next {b : ℕ} (h : SmallLower.okFrom allow $n R (Nat.mul 1024 b) 1024 = true) (h' : SmallLower.okBlocks allow $n R b = true) : SmallLower.okBlocks allow $n R (b + 1) = true := by
  rw [SmallLower.okBlocks, h, h']; rfl
theorem upto0 : SmallLower.okBlocks allow $n R 0 = true := rfl"
  for ((b = 0; b < B; b++)); do ALL="$ALL
theorem part$b : SmallLower.okFrom allow $n R (Nat.mul 1024 $b) 1024 = true := by decide +kernel
theorem upto$((b+1)) : SmallLower.okBlocks allow $n R $((b+1)) = true := next part$b upto$b"; done; ALL="$ALL
theorem all_sets : SmallLower.okBlocks allow $n R $B = true := upto$B"; fi
cat > $O/${X}Low.lean <<L
import N113.${X}Cls
import N113.SmallLower

/-! A graph on $n vertices for the lower bound; written by \`gen/smallfinal.sh $f\`. -/

namespace N113.${X}

open Finset RegularCert

/-- Rows of $n bits: bit \`$n x + y\` says whether \`x\` and \`y\` are adjacent. -/
def R : Nat := $N

def low : SimpleGraph (Fin $n) where
  Adj x y := R.testBit ($n * x + y) = true
  symm := by
    have : ∀ x y : Fin $n, R.testBit ($n * x + y) = true → R.testBit ($n * y + x) = true := by decide +kernel
    exact fun x y h => this x y h
  loopless := ⟨by
    have : ∀ x : Fin $n, ¬ R.testBit ($n * x + x) = true := by decide +kernel
    exact this⟩

set_option maxRecDepth 100000

$ALL

open scoped Classical in
/-- **A graph on $n vertices without a clique of $r vertices, an independent set of $s vertices or a regular induced subgraph on $W six vertices.** -/
theorem lower : low.CliqueFree $r ∧ low.IndepSetFree $s ∧ ¬ $REG low 6 := by
  have no : ∀ {S : Finset (Fin $n)}, S.Nonempty → ∀ {d : ℕ}, (∀ v ∈ S, (S.filter (low.Adj v)).card = d) → allow S.card d = false :=
    fun ne _ reg => SmallLower.no_bad (b := $B) low (fun _ _ => Iff.rfl) (by norm_num) (by norm_num) all_sets ne reg
  refine ⟨?_, ?_, fun h => ?_⟩
  · by_contra h
    obtain ⟨S, c, hd⟩ := SmallLower.of_clique (r := $r1) h
    have a := no (S := S) (card_pos.1 (by omega)) (d := $r1) (fun v hv => by convert hd v hv)
    simp [allow, c] at a
  · by_contra h
    obtain ⟨S, c, hd⟩ := SmallLower.of_indep h
    have a := no (S := S) (card_pos.1 (by omega)) (d := 0) (fun v hv => by convert hd v hv)
    simp [allow, c] at a
  · $SIX

end N113.${X}

#print axioms N113.${X}.lower
L
cat > $O/${X}Final.lean <<L
import N113.${X}Main
import N113.${X}Low
import N113.SmallUp

/-! The exact value $H of ${f:0:2}6($r,$s); written by \`gen/smallfinal.sh $f\`. -/

/-- **${f:0:2}6($r,$s) = $H**: every graph on at least $H vertices has a clique of $r vertices, an independent set of $s vertices or a regular induced subgraph on $W six vertices,
and some graph on $n vertices has none of them. -/
theorem N113.${f}_eq_$H :
    (∀ m ≥ $H, ∀ G : SimpleGraph (Fin m), ¬ G.CliqueFree $r ∨ ¬ G.IndepSetFree $s ∨ RegularCert.$REG G 6) ∧
      ∃ G : SimpleGraph (Fin $n), G.CliqueFree $r ∧ G.IndepSetFree $s ∧ ¬ RegularCert.$REG G 6 :=
  ⟨fun _ hm G => N113.SmallUp.up_$REG (Fin.castLEEmb hm) G (N113.${X}.upper _), N113.${X}.low, N113.${X}.lower⟩

#print axioms N113.${f}_eq_$H
L
