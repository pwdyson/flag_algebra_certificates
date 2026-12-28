import N113.EqbCls
import N113.SmallLower

/-! A graph on 17 vertices for the lower bound; written by `gen/smallfinal.sh eq44`. -/

namespace N113.Eqb

open Finset RegularCert

/-- Rows of 17 bits: bit `17 x + y` says whether `x` and `y` are adjacent. -/
def R : Nat := 395489526690433049272730944901637187116205831471242181382381334915245560979592037663230

def low : SimpleGraph (Fin 17) where
  Adj x y := R.testBit (17 * x + y) = true
  symm := by
    have : ∀ x y : Fin 17, R.testBit (17 * x + y) = true → R.testBit (17 * y + x) = true := by decide +kernel
    exact fun x y h => this x y h
  loopless := ⟨by
    have : ∀ x : Fin 17, ¬ R.testBit (17 * x + x) = true := by decide +kernel
    exact this⟩

set_option maxRecDepth 100000

theorem next {b : ℕ} (h : SmallLower.okFrom allow 17 R (Nat.mul 1024 b) 1024 = true) (h' : SmallLower.okBlocks allow 17 R b = true) : SmallLower.okBlocks allow 17 R (b + 1) = true := by
  rw [SmallLower.okBlocks, h, h']; rfl
theorem upto0 : SmallLower.okBlocks allow 17 R 0 = true := rfl
theorem part0 : SmallLower.okFrom allow 17 R (Nat.mul 1024 0) 1024 = true := by decide +kernel
theorem upto1 : SmallLower.okBlocks allow 17 R 1 = true := next part0 upto0
theorem part1 : SmallLower.okFrom allow 17 R (Nat.mul 1024 1) 1024 = true := by decide +kernel
theorem upto2 : SmallLower.okBlocks allow 17 R 2 = true := next part1 upto1
theorem part2 : SmallLower.okFrom allow 17 R (Nat.mul 1024 2) 1024 = true := by decide +kernel
theorem upto3 : SmallLower.okBlocks allow 17 R 3 = true := next part2 upto2
theorem part3 : SmallLower.okFrom allow 17 R (Nat.mul 1024 3) 1024 = true := by decide +kernel
theorem upto4 : SmallLower.okBlocks allow 17 R 4 = true := next part3 upto3
theorem part4 : SmallLower.okFrom allow 17 R (Nat.mul 1024 4) 1024 = true := by decide +kernel
theorem upto5 : SmallLower.okBlocks allow 17 R 5 = true := next part4 upto4
theorem part5 : SmallLower.okFrom allow 17 R (Nat.mul 1024 5) 1024 = true := by decide +kernel
theorem upto6 : SmallLower.okBlocks allow 17 R 6 = true := next part5 upto5
theorem part6 : SmallLower.okFrom allow 17 R (Nat.mul 1024 6) 1024 = true := by decide +kernel
theorem upto7 : SmallLower.okBlocks allow 17 R 7 = true := next part6 upto6
theorem part7 : SmallLower.okFrom allow 17 R (Nat.mul 1024 7) 1024 = true := by decide +kernel
theorem upto8 : SmallLower.okBlocks allow 17 R 8 = true := next part7 upto7
theorem part8 : SmallLower.okFrom allow 17 R (Nat.mul 1024 8) 1024 = true := by decide +kernel
theorem upto9 : SmallLower.okBlocks allow 17 R 9 = true := next part8 upto8
theorem part9 : SmallLower.okFrom allow 17 R (Nat.mul 1024 9) 1024 = true := by decide +kernel
theorem upto10 : SmallLower.okBlocks allow 17 R 10 = true := next part9 upto9
theorem part10 : SmallLower.okFrom allow 17 R (Nat.mul 1024 10) 1024 = true := by decide +kernel
theorem upto11 : SmallLower.okBlocks allow 17 R 11 = true := next part10 upto10
theorem part11 : SmallLower.okFrom allow 17 R (Nat.mul 1024 11) 1024 = true := by decide +kernel
theorem upto12 : SmallLower.okBlocks allow 17 R 12 = true := next part11 upto11
theorem part12 : SmallLower.okFrom allow 17 R (Nat.mul 1024 12) 1024 = true := by decide +kernel
theorem upto13 : SmallLower.okBlocks allow 17 R 13 = true := next part12 upto12
theorem part13 : SmallLower.okFrom allow 17 R (Nat.mul 1024 13) 1024 = true := by decide +kernel
theorem upto14 : SmallLower.okBlocks allow 17 R 14 = true := next part13 upto13
theorem part14 : SmallLower.okFrom allow 17 R (Nat.mul 1024 14) 1024 = true := by decide +kernel
theorem upto15 : SmallLower.okBlocks allow 17 R 15 = true := next part14 upto14
theorem part15 : SmallLower.okFrom allow 17 R (Nat.mul 1024 15) 1024 = true := by decide +kernel
theorem upto16 : SmallLower.okBlocks allow 17 R 16 = true := next part15 upto15
theorem part16 : SmallLower.okFrom allow 17 R (Nat.mul 1024 16) 1024 = true := by decide +kernel
theorem upto17 : SmallLower.okBlocks allow 17 R 17 = true := next part16 upto16
theorem part17 : SmallLower.okFrom allow 17 R (Nat.mul 1024 17) 1024 = true := by decide +kernel
theorem upto18 : SmallLower.okBlocks allow 17 R 18 = true := next part17 upto17
theorem part18 : SmallLower.okFrom allow 17 R (Nat.mul 1024 18) 1024 = true := by decide +kernel
theorem upto19 : SmallLower.okBlocks allow 17 R 19 = true := next part18 upto18
theorem part19 : SmallLower.okFrom allow 17 R (Nat.mul 1024 19) 1024 = true := by decide +kernel
theorem upto20 : SmallLower.okBlocks allow 17 R 20 = true := next part19 upto19
theorem part20 : SmallLower.okFrom allow 17 R (Nat.mul 1024 20) 1024 = true := by decide +kernel
theorem upto21 : SmallLower.okBlocks allow 17 R 21 = true := next part20 upto20
theorem part21 : SmallLower.okFrom allow 17 R (Nat.mul 1024 21) 1024 = true := by decide +kernel
theorem upto22 : SmallLower.okBlocks allow 17 R 22 = true := next part21 upto21
theorem part22 : SmallLower.okFrom allow 17 R (Nat.mul 1024 22) 1024 = true := by decide +kernel
theorem upto23 : SmallLower.okBlocks allow 17 R 23 = true := next part22 upto22
theorem part23 : SmallLower.okFrom allow 17 R (Nat.mul 1024 23) 1024 = true := by decide +kernel
theorem upto24 : SmallLower.okBlocks allow 17 R 24 = true := next part23 upto23
theorem part24 : SmallLower.okFrom allow 17 R (Nat.mul 1024 24) 1024 = true := by decide +kernel
theorem upto25 : SmallLower.okBlocks allow 17 R 25 = true := next part24 upto24
theorem part25 : SmallLower.okFrom allow 17 R (Nat.mul 1024 25) 1024 = true := by decide +kernel
theorem upto26 : SmallLower.okBlocks allow 17 R 26 = true := next part25 upto25
theorem part26 : SmallLower.okFrom allow 17 R (Nat.mul 1024 26) 1024 = true := by decide +kernel
theorem upto27 : SmallLower.okBlocks allow 17 R 27 = true := next part26 upto26
theorem part27 : SmallLower.okFrom allow 17 R (Nat.mul 1024 27) 1024 = true := by decide +kernel
theorem upto28 : SmallLower.okBlocks allow 17 R 28 = true := next part27 upto27
theorem part28 : SmallLower.okFrom allow 17 R (Nat.mul 1024 28) 1024 = true := by decide +kernel
theorem upto29 : SmallLower.okBlocks allow 17 R 29 = true := next part28 upto28
theorem part29 : SmallLower.okFrom allow 17 R (Nat.mul 1024 29) 1024 = true := by decide +kernel
theorem upto30 : SmallLower.okBlocks allow 17 R 30 = true := next part29 upto29
theorem part30 : SmallLower.okFrom allow 17 R (Nat.mul 1024 30) 1024 = true := by decide +kernel
theorem upto31 : SmallLower.okBlocks allow 17 R 31 = true := next part30 upto30
theorem part31 : SmallLower.okFrom allow 17 R (Nat.mul 1024 31) 1024 = true := by decide +kernel
theorem upto32 : SmallLower.okBlocks allow 17 R 32 = true := next part31 upto31
theorem part32 : SmallLower.okFrom allow 17 R (Nat.mul 1024 32) 1024 = true := by decide +kernel
theorem upto33 : SmallLower.okBlocks allow 17 R 33 = true := next part32 upto32
theorem part33 : SmallLower.okFrom allow 17 R (Nat.mul 1024 33) 1024 = true := by decide +kernel
theorem upto34 : SmallLower.okBlocks allow 17 R 34 = true := next part33 upto33
theorem part34 : SmallLower.okFrom allow 17 R (Nat.mul 1024 34) 1024 = true := by decide +kernel
theorem upto35 : SmallLower.okBlocks allow 17 R 35 = true := next part34 upto34
theorem part35 : SmallLower.okFrom allow 17 R (Nat.mul 1024 35) 1024 = true := by decide +kernel
theorem upto36 : SmallLower.okBlocks allow 17 R 36 = true := next part35 upto35
theorem part36 : SmallLower.okFrom allow 17 R (Nat.mul 1024 36) 1024 = true := by decide +kernel
theorem upto37 : SmallLower.okBlocks allow 17 R 37 = true := next part36 upto36
theorem part37 : SmallLower.okFrom allow 17 R (Nat.mul 1024 37) 1024 = true := by decide +kernel
theorem upto38 : SmallLower.okBlocks allow 17 R 38 = true := next part37 upto37
theorem part38 : SmallLower.okFrom allow 17 R (Nat.mul 1024 38) 1024 = true := by decide +kernel
theorem upto39 : SmallLower.okBlocks allow 17 R 39 = true := next part38 upto38
theorem part39 : SmallLower.okFrom allow 17 R (Nat.mul 1024 39) 1024 = true := by decide +kernel
theorem upto40 : SmallLower.okBlocks allow 17 R 40 = true := next part39 upto39
theorem part40 : SmallLower.okFrom allow 17 R (Nat.mul 1024 40) 1024 = true := by decide +kernel
theorem upto41 : SmallLower.okBlocks allow 17 R 41 = true := next part40 upto40
theorem part41 : SmallLower.okFrom allow 17 R (Nat.mul 1024 41) 1024 = true := by decide +kernel
theorem upto42 : SmallLower.okBlocks allow 17 R 42 = true := next part41 upto41
theorem part42 : SmallLower.okFrom allow 17 R (Nat.mul 1024 42) 1024 = true := by decide +kernel
theorem upto43 : SmallLower.okBlocks allow 17 R 43 = true := next part42 upto42
theorem part43 : SmallLower.okFrom allow 17 R (Nat.mul 1024 43) 1024 = true := by decide +kernel
theorem upto44 : SmallLower.okBlocks allow 17 R 44 = true := next part43 upto43
theorem part44 : SmallLower.okFrom allow 17 R (Nat.mul 1024 44) 1024 = true := by decide +kernel
theorem upto45 : SmallLower.okBlocks allow 17 R 45 = true := next part44 upto44
theorem part45 : SmallLower.okFrom allow 17 R (Nat.mul 1024 45) 1024 = true := by decide +kernel
theorem upto46 : SmallLower.okBlocks allow 17 R 46 = true := next part45 upto45
theorem part46 : SmallLower.okFrom allow 17 R (Nat.mul 1024 46) 1024 = true := by decide +kernel
theorem upto47 : SmallLower.okBlocks allow 17 R 47 = true := next part46 upto46
theorem part47 : SmallLower.okFrom allow 17 R (Nat.mul 1024 47) 1024 = true := by decide +kernel
theorem upto48 : SmallLower.okBlocks allow 17 R 48 = true := next part47 upto47
theorem part48 : SmallLower.okFrom allow 17 R (Nat.mul 1024 48) 1024 = true := by decide +kernel
theorem upto49 : SmallLower.okBlocks allow 17 R 49 = true := next part48 upto48
theorem part49 : SmallLower.okFrom allow 17 R (Nat.mul 1024 49) 1024 = true := by decide +kernel
theorem upto50 : SmallLower.okBlocks allow 17 R 50 = true := next part49 upto49
theorem part50 : SmallLower.okFrom allow 17 R (Nat.mul 1024 50) 1024 = true := by decide +kernel
theorem upto51 : SmallLower.okBlocks allow 17 R 51 = true := next part50 upto50
theorem part51 : SmallLower.okFrom allow 17 R (Nat.mul 1024 51) 1024 = true := by decide +kernel
theorem upto52 : SmallLower.okBlocks allow 17 R 52 = true := next part51 upto51
theorem part52 : SmallLower.okFrom allow 17 R (Nat.mul 1024 52) 1024 = true := by decide +kernel
theorem upto53 : SmallLower.okBlocks allow 17 R 53 = true := next part52 upto52
theorem part53 : SmallLower.okFrom allow 17 R (Nat.mul 1024 53) 1024 = true := by decide +kernel
theorem upto54 : SmallLower.okBlocks allow 17 R 54 = true := next part53 upto53
theorem part54 : SmallLower.okFrom allow 17 R (Nat.mul 1024 54) 1024 = true := by decide +kernel
theorem upto55 : SmallLower.okBlocks allow 17 R 55 = true := next part54 upto54
theorem part55 : SmallLower.okFrom allow 17 R (Nat.mul 1024 55) 1024 = true := by decide +kernel
theorem upto56 : SmallLower.okBlocks allow 17 R 56 = true := next part55 upto55
theorem part56 : SmallLower.okFrom allow 17 R (Nat.mul 1024 56) 1024 = true := by decide +kernel
theorem upto57 : SmallLower.okBlocks allow 17 R 57 = true := next part56 upto56
theorem part57 : SmallLower.okFrom allow 17 R (Nat.mul 1024 57) 1024 = true := by decide +kernel
theorem upto58 : SmallLower.okBlocks allow 17 R 58 = true := next part57 upto57
theorem part58 : SmallLower.okFrom allow 17 R (Nat.mul 1024 58) 1024 = true := by decide +kernel
theorem upto59 : SmallLower.okBlocks allow 17 R 59 = true := next part58 upto58
theorem part59 : SmallLower.okFrom allow 17 R (Nat.mul 1024 59) 1024 = true := by decide +kernel
theorem upto60 : SmallLower.okBlocks allow 17 R 60 = true := next part59 upto59
theorem part60 : SmallLower.okFrom allow 17 R (Nat.mul 1024 60) 1024 = true := by decide +kernel
theorem upto61 : SmallLower.okBlocks allow 17 R 61 = true := next part60 upto60
theorem part61 : SmallLower.okFrom allow 17 R (Nat.mul 1024 61) 1024 = true := by decide +kernel
theorem upto62 : SmallLower.okBlocks allow 17 R 62 = true := next part61 upto61
theorem part62 : SmallLower.okFrom allow 17 R (Nat.mul 1024 62) 1024 = true := by decide +kernel
theorem upto63 : SmallLower.okBlocks allow 17 R 63 = true := next part62 upto62
theorem part63 : SmallLower.okFrom allow 17 R (Nat.mul 1024 63) 1024 = true := by decide +kernel
theorem upto64 : SmallLower.okBlocks allow 17 R 64 = true := next part63 upto63
theorem part64 : SmallLower.okFrom allow 17 R (Nat.mul 1024 64) 1024 = true := by decide +kernel
theorem upto65 : SmallLower.okBlocks allow 17 R 65 = true := next part64 upto64
theorem part65 : SmallLower.okFrom allow 17 R (Nat.mul 1024 65) 1024 = true := by decide +kernel
theorem upto66 : SmallLower.okBlocks allow 17 R 66 = true := next part65 upto65
theorem part66 : SmallLower.okFrom allow 17 R (Nat.mul 1024 66) 1024 = true := by decide +kernel
theorem upto67 : SmallLower.okBlocks allow 17 R 67 = true := next part66 upto66
theorem part67 : SmallLower.okFrom allow 17 R (Nat.mul 1024 67) 1024 = true := by decide +kernel
theorem upto68 : SmallLower.okBlocks allow 17 R 68 = true := next part67 upto67
theorem part68 : SmallLower.okFrom allow 17 R (Nat.mul 1024 68) 1024 = true := by decide +kernel
theorem upto69 : SmallLower.okBlocks allow 17 R 69 = true := next part68 upto68
theorem part69 : SmallLower.okFrom allow 17 R (Nat.mul 1024 69) 1024 = true := by decide +kernel
theorem upto70 : SmallLower.okBlocks allow 17 R 70 = true := next part69 upto69
theorem part70 : SmallLower.okFrom allow 17 R (Nat.mul 1024 70) 1024 = true := by decide +kernel
theorem upto71 : SmallLower.okBlocks allow 17 R 71 = true := next part70 upto70
theorem part71 : SmallLower.okFrom allow 17 R (Nat.mul 1024 71) 1024 = true := by decide +kernel
theorem upto72 : SmallLower.okBlocks allow 17 R 72 = true := next part71 upto71
theorem part72 : SmallLower.okFrom allow 17 R (Nat.mul 1024 72) 1024 = true := by decide +kernel
theorem upto73 : SmallLower.okBlocks allow 17 R 73 = true := next part72 upto72
theorem part73 : SmallLower.okFrom allow 17 R (Nat.mul 1024 73) 1024 = true := by decide +kernel
theorem upto74 : SmallLower.okBlocks allow 17 R 74 = true := next part73 upto73
theorem part74 : SmallLower.okFrom allow 17 R (Nat.mul 1024 74) 1024 = true := by decide +kernel
theorem upto75 : SmallLower.okBlocks allow 17 R 75 = true := next part74 upto74
theorem part75 : SmallLower.okFrom allow 17 R (Nat.mul 1024 75) 1024 = true := by decide +kernel
theorem upto76 : SmallLower.okBlocks allow 17 R 76 = true := next part75 upto75
theorem part76 : SmallLower.okFrom allow 17 R (Nat.mul 1024 76) 1024 = true := by decide +kernel
theorem upto77 : SmallLower.okBlocks allow 17 R 77 = true := next part76 upto76
theorem part77 : SmallLower.okFrom allow 17 R (Nat.mul 1024 77) 1024 = true := by decide +kernel
theorem upto78 : SmallLower.okBlocks allow 17 R 78 = true := next part77 upto77
theorem part78 : SmallLower.okFrom allow 17 R (Nat.mul 1024 78) 1024 = true := by decide +kernel
theorem upto79 : SmallLower.okBlocks allow 17 R 79 = true := next part78 upto78
theorem part79 : SmallLower.okFrom allow 17 R (Nat.mul 1024 79) 1024 = true := by decide +kernel
theorem upto80 : SmallLower.okBlocks allow 17 R 80 = true := next part79 upto79
theorem part80 : SmallLower.okFrom allow 17 R (Nat.mul 1024 80) 1024 = true := by decide +kernel
theorem upto81 : SmallLower.okBlocks allow 17 R 81 = true := next part80 upto80
theorem part81 : SmallLower.okFrom allow 17 R (Nat.mul 1024 81) 1024 = true := by decide +kernel
theorem upto82 : SmallLower.okBlocks allow 17 R 82 = true := next part81 upto81
theorem part82 : SmallLower.okFrom allow 17 R (Nat.mul 1024 82) 1024 = true := by decide +kernel
theorem upto83 : SmallLower.okBlocks allow 17 R 83 = true := next part82 upto82
theorem part83 : SmallLower.okFrom allow 17 R (Nat.mul 1024 83) 1024 = true := by decide +kernel
theorem upto84 : SmallLower.okBlocks allow 17 R 84 = true := next part83 upto83
theorem part84 : SmallLower.okFrom allow 17 R (Nat.mul 1024 84) 1024 = true := by decide +kernel
theorem upto85 : SmallLower.okBlocks allow 17 R 85 = true := next part84 upto84
theorem part85 : SmallLower.okFrom allow 17 R (Nat.mul 1024 85) 1024 = true := by decide +kernel
theorem upto86 : SmallLower.okBlocks allow 17 R 86 = true := next part85 upto85
theorem part86 : SmallLower.okFrom allow 17 R (Nat.mul 1024 86) 1024 = true := by decide +kernel
theorem upto87 : SmallLower.okBlocks allow 17 R 87 = true := next part86 upto86
theorem part87 : SmallLower.okFrom allow 17 R (Nat.mul 1024 87) 1024 = true := by decide +kernel
theorem upto88 : SmallLower.okBlocks allow 17 R 88 = true := next part87 upto87
theorem part88 : SmallLower.okFrom allow 17 R (Nat.mul 1024 88) 1024 = true := by decide +kernel
theorem upto89 : SmallLower.okBlocks allow 17 R 89 = true := next part88 upto88
theorem part89 : SmallLower.okFrom allow 17 R (Nat.mul 1024 89) 1024 = true := by decide +kernel
theorem upto90 : SmallLower.okBlocks allow 17 R 90 = true := next part89 upto89
theorem part90 : SmallLower.okFrom allow 17 R (Nat.mul 1024 90) 1024 = true := by decide +kernel
theorem upto91 : SmallLower.okBlocks allow 17 R 91 = true := next part90 upto90
theorem part91 : SmallLower.okFrom allow 17 R (Nat.mul 1024 91) 1024 = true := by decide +kernel
theorem upto92 : SmallLower.okBlocks allow 17 R 92 = true := next part91 upto91
theorem part92 : SmallLower.okFrom allow 17 R (Nat.mul 1024 92) 1024 = true := by decide +kernel
theorem upto93 : SmallLower.okBlocks allow 17 R 93 = true := next part92 upto92
theorem part93 : SmallLower.okFrom allow 17 R (Nat.mul 1024 93) 1024 = true := by decide +kernel
theorem upto94 : SmallLower.okBlocks allow 17 R 94 = true := next part93 upto93
theorem part94 : SmallLower.okFrom allow 17 R (Nat.mul 1024 94) 1024 = true := by decide +kernel
theorem upto95 : SmallLower.okBlocks allow 17 R 95 = true := next part94 upto94
theorem part95 : SmallLower.okFrom allow 17 R (Nat.mul 1024 95) 1024 = true := by decide +kernel
theorem upto96 : SmallLower.okBlocks allow 17 R 96 = true := next part95 upto95
theorem part96 : SmallLower.okFrom allow 17 R (Nat.mul 1024 96) 1024 = true := by decide +kernel
theorem upto97 : SmallLower.okBlocks allow 17 R 97 = true := next part96 upto96
theorem part97 : SmallLower.okFrom allow 17 R (Nat.mul 1024 97) 1024 = true := by decide +kernel
theorem upto98 : SmallLower.okBlocks allow 17 R 98 = true := next part97 upto97
theorem part98 : SmallLower.okFrom allow 17 R (Nat.mul 1024 98) 1024 = true := by decide +kernel
theorem upto99 : SmallLower.okBlocks allow 17 R 99 = true := next part98 upto98
theorem part99 : SmallLower.okFrom allow 17 R (Nat.mul 1024 99) 1024 = true := by decide +kernel
theorem upto100 : SmallLower.okBlocks allow 17 R 100 = true := next part99 upto99
theorem part100 : SmallLower.okFrom allow 17 R (Nat.mul 1024 100) 1024 = true := by decide +kernel
theorem upto101 : SmallLower.okBlocks allow 17 R 101 = true := next part100 upto100
theorem part101 : SmallLower.okFrom allow 17 R (Nat.mul 1024 101) 1024 = true := by decide +kernel
theorem upto102 : SmallLower.okBlocks allow 17 R 102 = true := next part101 upto101
theorem part102 : SmallLower.okFrom allow 17 R (Nat.mul 1024 102) 1024 = true := by decide +kernel
theorem upto103 : SmallLower.okBlocks allow 17 R 103 = true := next part102 upto102
theorem part103 : SmallLower.okFrom allow 17 R (Nat.mul 1024 103) 1024 = true := by decide +kernel
theorem upto104 : SmallLower.okBlocks allow 17 R 104 = true := next part103 upto103
theorem part104 : SmallLower.okFrom allow 17 R (Nat.mul 1024 104) 1024 = true := by decide +kernel
theorem upto105 : SmallLower.okBlocks allow 17 R 105 = true := next part104 upto104
theorem part105 : SmallLower.okFrom allow 17 R (Nat.mul 1024 105) 1024 = true := by decide +kernel
theorem upto106 : SmallLower.okBlocks allow 17 R 106 = true := next part105 upto105
theorem part106 : SmallLower.okFrom allow 17 R (Nat.mul 1024 106) 1024 = true := by decide +kernel
theorem upto107 : SmallLower.okBlocks allow 17 R 107 = true := next part106 upto106
theorem part107 : SmallLower.okFrom allow 17 R (Nat.mul 1024 107) 1024 = true := by decide +kernel
theorem upto108 : SmallLower.okBlocks allow 17 R 108 = true := next part107 upto107
theorem part108 : SmallLower.okFrom allow 17 R (Nat.mul 1024 108) 1024 = true := by decide +kernel
theorem upto109 : SmallLower.okBlocks allow 17 R 109 = true := next part108 upto108
theorem part109 : SmallLower.okFrom allow 17 R (Nat.mul 1024 109) 1024 = true := by decide +kernel
theorem upto110 : SmallLower.okBlocks allow 17 R 110 = true := next part109 upto109
theorem part110 : SmallLower.okFrom allow 17 R (Nat.mul 1024 110) 1024 = true := by decide +kernel
theorem upto111 : SmallLower.okBlocks allow 17 R 111 = true := next part110 upto110
theorem part111 : SmallLower.okFrom allow 17 R (Nat.mul 1024 111) 1024 = true := by decide +kernel
theorem upto112 : SmallLower.okBlocks allow 17 R 112 = true := next part111 upto111
theorem part112 : SmallLower.okFrom allow 17 R (Nat.mul 1024 112) 1024 = true := by decide +kernel
theorem upto113 : SmallLower.okBlocks allow 17 R 113 = true := next part112 upto112
theorem part113 : SmallLower.okFrom allow 17 R (Nat.mul 1024 113) 1024 = true := by decide +kernel
theorem upto114 : SmallLower.okBlocks allow 17 R 114 = true := next part113 upto113
theorem part114 : SmallLower.okFrom allow 17 R (Nat.mul 1024 114) 1024 = true := by decide +kernel
theorem upto115 : SmallLower.okBlocks allow 17 R 115 = true := next part114 upto114
theorem part115 : SmallLower.okFrom allow 17 R (Nat.mul 1024 115) 1024 = true := by decide +kernel
theorem upto116 : SmallLower.okBlocks allow 17 R 116 = true := next part115 upto115
theorem part116 : SmallLower.okFrom allow 17 R (Nat.mul 1024 116) 1024 = true := by decide +kernel
theorem upto117 : SmallLower.okBlocks allow 17 R 117 = true := next part116 upto116
theorem part117 : SmallLower.okFrom allow 17 R (Nat.mul 1024 117) 1024 = true := by decide +kernel
theorem upto118 : SmallLower.okBlocks allow 17 R 118 = true := next part117 upto117
theorem part118 : SmallLower.okFrom allow 17 R (Nat.mul 1024 118) 1024 = true := by decide +kernel
theorem upto119 : SmallLower.okBlocks allow 17 R 119 = true := next part118 upto118
theorem part119 : SmallLower.okFrom allow 17 R (Nat.mul 1024 119) 1024 = true := by decide +kernel
theorem upto120 : SmallLower.okBlocks allow 17 R 120 = true := next part119 upto119
theorem part120 : SmallLower.okFrom allow 17 R (Nat.mul 1024 120) 1024 = true := by decide +kernel
theorem upto121 : SmallLower.okBlocks allow 17 R 121 = true := next part120 upto120
theorem part121 : SmallLower.okFrom allow 17 R (Nat.mul 1024 121) 1024 = true := by decide +kernel
theorem upto122 : SmallLower.okBlocks allow 17 R 122 = true := next part121 upto121
theorem part122 : SmallLower.okFrom allow 17 R (Nat.mul 1024 122) 1024 = true := by decide +kernel
theorem upto123 : SmallLower.okBlocks allow 17 R 123 = true := next part122 upto122
theorem part123 : SmallLower.okFrom allow 17 R (Nat.mul 1024 123) 1024 = true := by decide +kernel
theorem upto124 : SmallLower.okBlocks allow 17 R 124 = true := next part123 upto123
theorem part124 : SmallLower.okFrom allow 17 R (Nat.mul 1024 124) 1024 = true := by decide +kernel
theorem upto125 : SmallLower.okBlocks allow 17 R 125 = true := next part124 upto124
theorem part125 : SmallLower.okFrom allow 17 R (Nat.mul 1024 125) 1024 = true := by decide +kernel
theorem upto126 : SmallLower.okBlocks allow 17 R 126 = true := next part125 upto125
theorem part126 : SmallLower.okFrom allow 17 R (Nat.mul 1024 126) 1024 = true := by decide +kernel
theorem upto127 : SmallLower.okBlocks allow 17 R 127 = true := next part126 upto126
theorem part127 : SmallLower.okFrom allow 17 R (Nat.mul 1024 127) 1024 = true := by decide +kernel
theorem upto128 : SmallLower.okBlocks allow 17 R 128 = true := next part127 upto127
theorem all_sets : SmallLower.okBlocks allow 17 R 128 = true := upto128

open scoped Classical in
/-- **A graph on 17 vertices without a clique of 4 vertices, an independent set of 4 vertices or a regular induced subgraph on exactly six vertices.** -/
theorem lower : low.CliqueFree 4 ∧ low.IndepSetFree 4 ∧ ¬ HasReg low 6 := by
  have no : ∀ {S : Finset (Fin 17)}, S.Nonempty → ∀ {d : ℕ}, (∀ v ∈ S, (S.filter (low.Adj v)).card = d) → allow S.card d = false :=
    fun ne _ reg => SmallLower.no_bad (b := 128) low (fun _ _ => Iff.rfl) (by norm_num) (by norm_num) all_sets ne reg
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
    simp [allow, c] at a

end N113.Eqb

#print axioms N113.Eqb.lower
