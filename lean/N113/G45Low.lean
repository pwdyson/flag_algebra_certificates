import N113.G45Cls
import N113.SmallLower

/-! A graph on 18 vertices for the lower bound; written by `gen/smallfinal.sh eq45`. -/

namespace N113.G45

open Finset RegularCert

/-- Rows of 18 bits: bit `18 x + y` says whether `x` and `y` are adjacent. -/
def R : Nat := 13588837016241551671821536862124801722571407650898199396065785827093605784909544670060666510376960

def low : SimpleGraph (Fin 18) where
  Adj x y := R.testBit (18 * x + y) = true
  symm := by
    have : ∀ x y : Fin 18, R.testBit (18 * x + y) = true → R.testBit (18 * y + x) = true := by decide +kernel
    exact fun x y h => this x y h
  loopless := ⟨by
    have : ∀ x : Fin 18, ¬ R.testBit (18 * x + x) = true := by decide +kernel
    exact this⟩

set_option maxRecDepth 100000

theorem next {b : ℕ} (h : SmallLower.okFrom allow 18 R (Nat.mul 1024 b) 1024 = true) (h' : SmallLower.okBlocks allow 18 R b = true) : SmallLower.okBlocks allow 18 R (b + 1) = true := by
  rw [SmallLower.okBlocks, h, h']; rfl
theorem upto0 : SmallLower.okBlocks allow 18 R 0 = true := rfl
theorem part0 : SmallLower.okFrom allow 18 R (Nat.mul 1024 0) 1024 = true := by decide +kernel
theorem upto1 : SmallLower.okBlocks allow 18 R 1 = true := next part0 upto0
theorem part1 : SmallLower.okFrom allow 18 R (Nat.mul 1024 1) 1024 = true := by decide +kernel
theorem upto2 : SmallLower.okBlocks allow 18 R 2 = true := next part1 upto1
theorem part2 : SmallLower.okFrom allow 18 R (Nat.mul 1024 2) 1024 = true := by decide +kernel
theorem upto3 : SmallLower.okBlocks allow 18 R 3 = true := next part2 upto2
theorem part3 : SmallLower.okFrom allow 18 R (Nat.mul 1024 3) 1024 = true := by decide +kernel
theorem upto4 : SmallLower.okBlocks allow 18 R 4 = true := next part3 upto3
theorem part4 : SmallLower.okFrom allow 18 R (Nat.mul 1024 4) 1024 = true := by decide +kernel
theorem upto5 : SmallLower.okBlocks allow 18 R 5 = true := next part4 upto4
theorem part5 : SmallLower.okFrom allow 18 R (Nat.mul 1024 5) 1024 = true := by decide +kernel
theorem upto6 : SmallLower.okBlocks allow 18 R 6 = true := next part5 upto5
theorem part6 : SmallLower.okFrom allow 18 R (Nat.mul 1024 6) 1024 = true := by decide +kernel
theorem upto7 : SmallLower.okBlocks allow 18 R 7 = true := next part6 upto6
theorem part7 : SmallLower.okFrom allow 18 R (Nat.mul 1024 7) 1024 = true := by decide +kernel
theorem upto8 : SmallLower.okBlocks allow 18 R 8 = true := next part7 upto7
theorem part8 : SmallLower.okFrom allow 18 R (Nat.mul 1024 8) 1024 = true := by decide +kernel
theorem upto9 : SmallLower.okBlocks allow 18 R 9 = true := next part8 upto8
theorem part9 : SmallLower.okFrom allow 18 R (Nat.mul 1024 9) 1024 = true := by decide +kernel
theorem upto10 : SmallLower.okBlocks allow 18 R 10 = true := next part9 upto9
theorem part10 : SmallLower.okFrom allow 18 R (Nat.mul 1024 10) 1024 = true := by decide +kernel
theorem upto11 : SmallLower.okBlocks allow 18 R 11 = true := next part10 upto10
theorem part11 : SmallLower.okFrom allow 18 R (Nat.mul 1024 11) 1024 = true := by decide +kernel
theorem upto12 : SmallLower.okBlocks allow 18 R 12 = true := next part11 upto11
theorem part12 : SmallLower.okFrom allow 18 R (Nat.mul 1024 12) 1024 = true := by decide +kernel
theorem upto13 : SmallLower.okBlocks allow 18 R 13 = true := next part12 upto12
theorem part13 : SmallLower.okFrom allow 18 R (Nat.mul 1024 13) 1024 = true := by decide +kernel
theorem upto14 : SmallLower.okBlocks allow 18 R 14 = true := next part13 upto13
theorem part14 : SmallLower.okFrom allow 18 R (Nat.mul 1024 14) 1024 = true := by decide +kernel
theorem upto15 : SmallLower.okBlocks allow 18 R 15 = true := next part14 upto14
theorem part15 : SmallLower.okFrom allow 18 R (Nat.mul 1024 15) 1024 = true := by decide +kernel
theorem upto16 : SmallLower.okBlocks allow 18 R 16 = true := next part15 upto15
theorem part16 : SmallLower.okFrom allow 18 R (Nat.mul 1024 16) 1024 = true := by decide +kernel
theorem upto17 : SmallLower.okBlocks allow 18 R 17 = true := next part16 upto16
theorem part17 : SmallLower.okFrom allow 18 R (Nat.mul 1024 17) 1024 = true := by decide +kernel
theorem upto18 : SmallLower.okBlocks allow 18 R 18 = true := next part17 upto17
theorem part18 : SmallLower.okFrom allow 18 R (Nat.mul 1024 18) 1024 = true := by decide +kernel
theorem upto19 : SmallLower.okBlocks allow 18 R 19 = true := next part18 upto18
theorem part19 : SmallLower.okFrom allow 18 R (Nat.mul 1024 19) 1024 = true := by decide +kernel
theorem upto20 : SmallLower.okBlocks allow 18 R 20 = true := next part19 upto19
theorem part20 : SmallLower.okFrom allow 18 R (Nat.mul 1024 20) 1024 = true := by decide +kernel
theorem upto21 : SmallLower.okBlocks allow 18 R 21 = true := next part20 upto20
theorem part21 : SmallLower.okFrom allow 18 R (Nat.mul 1024 21) 1024 = true := by decide +kernel
theorem upto22 : SmallLower.okBlocks allow 18 R 22 = true := next part21 upto21
theorem part22 : SmallLower.okFrom allow 18 R (Nat.mul 1024 22) 1024 = true := by decide +kernel
theorem upto23 : SmallLower.okBlocks allow 18 R 23 = true := next part22 upto22
theorem part23 : SmallLower.okFrom allow 18 R (Nat.mul 1024 23) 1024 = true := by decide +kernel
theorem upto24 : SmallLower.okBlocks allow 18 R 24 = true := next part23 upto23
theorem part24 : SmallLower.okFrom allow 18 R (Nat.mul 1024 24) 1024 = true := by decide +kernel
theorem upto25 : SmallLower.okBlocks allow 18 R 25 = true := next part24 upto24
theorem part25 : SmallLower.okFrom allow 18 R (Nat.mul 1024 25) 1024 = true := by decide +kernel
theorem upto26 : SmallLower.okBlocks allow 18 R 26 = true := next part25 upto25
theorem part26 : SmallLower.okFrom allow 18 R (Nat.mul 1024 26) 1024 = true := by decide +kernel
theorem upto27 : SmallLower.okBlocks allow 18 R 27 = true := next part26 upto26
theorem part27 : SmallLower.okFrom allow 18 R (Nat.mul 1024 27) 1024 = true := by decide +kernel
theorem upto28 : SmallLower.okBlocks allow 18 R 28 = true := next part27 upto27
theorem part28 : SmallLower.okFrom allow 18 R (Nat.mul 1024 28) 1024 = true := by decide +kernel
theorem upto29 : SmallLower.okBlocks allow 18 R 29 = true := next part28 upto28
theorem part29 : SmallLower.okFrom allow 18 R (Nat.mul 1024 29) 1024 = true := by decide +kernel
theorem upto30 : SmallLower.okBlocks allow 18 R 30 = true := next part29 upto29
theorem part30 : SmallLower.okFrom allow 18 R (Nat.mul 1024 30) 1024 = true := by decide +kernel
theorem upto31 : SmallLower.okBlocks allow 18 R 31 = true := next part30 upto30
theorem part31 : SmallLower.okFrom allow 18 R (Nat.mul 1024 31) 1024 = true := by decide +kernel
theorem upto32 : SmallLower.okBlocks allow 18 R 32 = true := next part31 upto31
theorem part32 : SmallLower.okFrom allow 18 R (Nat.mul 1024 32) 1024 = true := by decide +kernel
theorem upto33 : SmallLower.okBlocks allow 18 R 33 = true := next part32 upto32
theorem part33 : SmallLower.okFrom allow 18 R (Nat.mul 1024 33) 1024 = true := by decide +kernel
theorem upto34 : SmallLower.okBlocks allow 18 R 34 = true := next part33 upto33
theorem part34 : SmallLower.okFrom allow 18 R (Nat.mul 1024 34) 1024 = true := by decide +kernel
theorem upto35 : SmallLower.okBlocks allow 18 R 35 = true := next part34 upto34
theorem part35 : SmallLower.okFrom allow 18 R (Nat.mul 1024 35) 1024 = true := by decide +kernel
theorem upto36 : SmallLower.okBlocks allow 18 R 36 = true := next part35 upto35
theorem part36 : SmallLower.okFrom allow 18 R (Nat.mul 1024 36) 1024 = true := by decide +kernel
theorem upto37 : SmallLower.okBlocks allow 18 R 37 = true := next part36 upto36
theorem part37 : SmallLower.okFrom allow 18 R (Nat.mul 1024 37) 1024 = true := by decide +kernel
theorem upto38 : SmallLower.okBlocks allow 18 R 38 = true := next part37 upto37
theorem part38 : SmallLower.okFrom allow 18 R (Nat.mul 1024 38) 1024 = true := by decide +kernel
theorem upto39 : SmallLower.okBlocks allow 18 R 39 = true := next part38 upto38
theorem part39 : SmallLower.okFrom allow 18 R (Nat.mul 1024 39) 1024 = true := by decide +kernel
theorem upto40 : SmallLower.okBlocks allow 18 R 40 = true := next part39 upto39
theorem part40 : SmallLower.okFrom allow 18 R (Nat.mul 1024 40) 1024 = true := by decide +kernel
theorem upto41 : SmallLower.okBlocks allow 18 R 41 = true := next part40 upto40
theorem part41 : SmallLower.okFrom allow 18 R (Nat.mul 1024 41) 1024 = true := by decide +kernel
theorem upto42 : SmallLower.okBlocks allow 18 R 42 = true := next part41 upto41
theorem part42 : SmallLower.okFrom allow 18 R (Nat.mul 1024 42) 1024 = true := by decide +kernel
theorem upto43 : SmallLower.okBlocks allow 18 R 43 = true := next part42 upto42
theorem part43 : SmallLower.okFrom allow 18 R (Nat.mul 1024 43) 1024 = true := by decide +kernel
theorem upto44 : SmallLower.okBlocks allow 18 R 44 = true := next part43 upto43
theorem part44 : SmallLower.okFrom allow 18 R (Nat.mul 1024 44) 1024 = true := by decide +kernel
theorem upto45 : SmallLower.okBlocks allow 18 R 45 = true := next part44 upto44
theorem part45 : SmallLower.okFrom allow 18 R (Nat.mul 1024 45) 1024 = true := by decide +kernel
theorem upto46 : SmallLower.okBlocks allow 18 R 46 = true := next part45 upto45
theorem part46 : SmallLower.okFrom allow 18 R (Nat.mul 1024 46) 1024 = true := by decide +kernel
theorem upto47 : SmallLower.okBlocks allow 18 R 47 = true := next part46 upto46
theorem part47 : SmallLower.okFrom allow 18 R (Nat.mul 1024 47) 1024 = true := by decide +kernel
theorem upto48 : SmallLower.okBlocks allow 18 R 48 = true := next part47 upto47
theorem part48 : SmallLower.okFrom allow 18 R (Nat.mul 1024 48) 1024 = true := by decide +kernel
theorem upto49 : SmallLower.okBlocks allow 18 R 49 = true := next part48 upto48
theorem part49 : SmallLower.okFrom allow 18 R (Nat.mul 1024 49) 1024 = true := by decide +kernel
theorem upto50 : SmallLower.okBlocks allow 18 R 50 = true := next part49 upto49
theorem part50 : SmallLower.okFrom allow 18 R (Nat.mul 1024 50) 1024 = true := by decide +kernel
theorem upto51 : SmallLower.okBlocks allow 18 R 51 = true := next part50 upto50
theorem part51 : SmallLower.okFrom allow 18 R (Nat.mul 1024 51) 1024 = true := by decide +kernel
theorem upto52 : SmallLower.okBlocks allow 18 R 52 = true := next part51 upto51
theorem part52 : SmallLower.okFrom allow 18 R (Nat.mul 1024 52) 1024 = true := by decide +kernel
theorem upto53 : SmallLower.okBlocks allow 18 R 53 = true := next part52 upto52
theorem part53 : SmallLower.okFrom allow 18 R (Nat.mul 1024 53) 1024 = true := by decide +kernel
theorem upto54 : SmallLower.okBlocks allow 18 R 54 = true := next part53 upto53
theorem part54 : SmallLower.okFrom allow 18 R (Nat.mul 1024 54) 1024 = true := by decide +kernel
theorem upto55 : SmallLower.okBlocks allow 18 R 55 = true := next part54 upto54
theorem part55 : SmallLower.okFrom allow 18 R (Nat.mul 1024 55) 1024 = true := by decide +kernel
theorem upto56 : SmallLower.okBlocks allow 18 R 56 = true := next part55 upto55
theorem part56 : SmallLower.okFrom allow 18 R (Nat.mul 1024 56) 1024 = true := by decide +kernel
theorem upto57 : SmallLower.okBlocks allow 18 R 57 = true := next part56 upto56
theorem part57 : SmallLower.okFrom allow 18 R (Nat.mul 1024 57) 1024 = true := by decide +kernel
theorem upto58 : SmallLower.okBlocks allow 18 R 58 = true := next part57 upto57
theorem part58 : SmallLower.okFrom allow 18 R (Nat.mul 1024 58) 1024 = true := by decide +kernel
theorem upto59 : SmallLower.okBlocks allow 18 R 59 = true := next part58 upto58
theorem part59 : SmallLower.okFrom allow 18 R (Nat.mul 1024 59) 1024 = true := by decide +kernel
theorem upto60 : SmallLower.okBlocks allow 18 R 60 = true := next part59 upto59
theorem part60 : SmallLower.okFrom allow 18 R (Nat.mul 1024 60) 1024 = true := by decide +kernel
theorem upto61 : SmallLower.okBlocks allow 18 R 61 = true := next part60 upto60
theorem part61 : SmallLower.okFrom allow 18 R (Nat.mul 1024 61) 1024 = true := by decide +kernel
theorem upto62 : SmallLower.okBlocks allow 18 R 62 = true := next part61 upto61
theorem part62 : SmallLower.okFrom allow 18 R (Nat.mul 1024 62) 1024 = true := by decide +kernel
theorem upto63 : SmallLower.okBlocks allow 18 R 63 = true := next part62 upto62
theorem part63 : SmallLower.okFrom allow 18 R (Nat.mul 1024 63) 1024 = true := by decide +kernel
theorem upto64 : SmallLower.okBlocks allow 18 R 64 = true := next part63 upto63
theorem part64 : SmallLower.okFrom allow 18 R (Nat.mul 1024 64) 1024 = true := by decide +kernel
theorem upto65 : SmallLower.okBlocks allow 18 R 65 = true := next part64 upto64
theorem part65 : SmallLower.okFrom allow 18 R (Nat.mul 1024 65) 1024 = true := by decide +kernel
theorem upto66 : SmallLower.okBlocks allow 18 R 66 = true := next part65 upto65
theorem part66 : SmallLower.okFrom allow 18 R (Nat.mul 1024 66) 1024 = true := by decide +kernel
theorem upto67 : SmallLower.okBlocks allow 18 R 67 = true := next part66 upto66
theorem part67 : SmallLower.okFrom allow 18 R (Nat.mul 1024 67) 1024 = true := by decide +kernel
theorem upto68 : SmallLower.okBlocks allow 18 R 68 = true := next part67 upto67
theorem part68 : SmallLower.okFrom allow 18 R (Nat.mul 1024 68) 1024 = true := by decide +kernel
theorem upto69 : SmallLower.okBlocks allow 18 R 69 = true := next part68 upto68
theorem part69 : SmallLower.okFrom allow 18 R (Nat.mul 1024 69) 1024 = true := by decide +kernel
theorem upto70 : SmallLower.okBlocks allow 18 R 70 = true := next part69 upto69
theorem part70 : SmallLower.okFrom allow 18 R (Nat.mul 1024 70) 1024 = true := by decide +kernel
theorem upto71 : SmallLower.okBlocks allow 18 R 71 = true := next part70 upto70
theorem part71 : SmallLower.okFrom allow 18 R (Nat.mul 1024 71) 1024 = true := by decide +kernel
theorem upto72 : SmallLower.okBlocks allow 18 R 72 = true := next part71 upto71
theorem part72 : SmallLower.okFrom allow 18 R (Nat.mul 1024 72) 1024 = true := by decide +kernel
theorem upto73 : SmallLower.okBlocks allow 18 R 73 = true := next part72 upto72
theorem part73 : SmallLower.okFrom allow 18 R (Nat.mul 1024 73) 1024 = true := by decide +kernel
theorem upto74 : SmallLower.okBlocks allow 18 R 74 = true := next part73 upto73
theorem part74 : SmallLower.okFrom allow 18 R (Nat.mul 1024 74) 1024 = true := by decide +kernel
theorem upto75 : SmallLower.okBlocks allow 18 R 75 = true := next part74 upto74
theorem part75 : SmallLower.okFrom allow 18 R (Nat.mul 1024 75) 1024 = true := by decide +kernel
theorem upto76 : SmallLower.okBlocks allow 18 R 76 = true := next part75 upto75
theorem part76 : SmallLower.okFrom allow 18 R (Nat.mul 1024 76) 1024 = true := by decide +kernel
theorem upto77 : SmallLower.okBlocks allow 18 R 77 = true := next part76 upto76
theorem part77 : SmallLower.okFrom allow 18 R (Nat.mul 1024 77) 1024 = true := by decide +kernel
theorem upto78 : SmallLower.okBlocks allow 18 R 78 = true := next part77 upto77
theorem part78 : SmallLower.okFrom allow 18 R (Nat.mul 1024 78) 1024 = true := by decide +kernel
theorem upto79 : SmallLower.okBlocks allow 18 R 79 = true := next part78 upto78
theorem part79 : SmallLower.okFrom allow 18 R (Nat.mul 1024 79) 1024 = true := by decide +kernel
theorem upto80 : SmallLower.okBlocks allow 18 R 80 = true := next part79 upto79
theorem part80 : SmallLower.okFrom allow 18 R (Nat.mul 1024 80) 1024 = true := by decide +kernel
theorem upto81 : SmallLower.okBlocks allow 18 R 81 = true := next part80 upto80
theorem part81 : SmallLower.okFrom allow 18 R (Nat.mul 1024 81) 1024 = true := by decide +kernel
theorem upto82 : SmallLower.okBlocks allow 18 R 82 = true := next part81 upto81
theorem part82 : SmallLower.okFrom allow 18 R (Nat.mul 1024 82) 1024 = true := by decide +kernel
theorem upto83 : SmallLower.okBlocks allow 18 R 83 = true := next part82 upto82
theorem part83 : SmallLower.okFrom allow 18 R (Nat.mul 1024 83) 1024 = true := by decide +kernel
theorem upto84 : SmallLower.okBlocks allow 18 R 84 = true := next part83 upto83
theorem part84 : SmallLower.okFrom allow 18 R (Nat.mul 1024 84) 1024 = true := by decide +kernel
theorem upto85 : SmallLower.okBlocks allow 18 R 85 = true := next part84 upto84
theorem part85 : SmallLower.okFrom allow 18 R (Nat.mul 1024 85) 1024 = true := by decide +kernel
theorem upto86 : SmallLower.okBlocks allow 18 R 86 = true := next part85 upto85
theorem part86 : SmallLower.okFrom allow 18 R (Nat.mul 1024 86) 1024 = true := by decide +kernel
theorem upto87 : SmallLower.okBlocks allow 18 R 87 = true := next part86 upto86
theorem part87 : SmallLower.okFrom allow 18 R (Nat.mul 1024 87) 1024 = true := by decide +kernel
theorem upto88 : SmallLower.okBlocks allow 18 R 88 = true := next part87 upto87
theorem part88 : SmallLower.okFrom allow 18 R (Nat.mul 1024 88) 1024 = true := by decide +kernel
theorem upto89 : SmallLower.okBlocks allow 18 R 89 = true := next part88 upto88
theorem part89 : SmallLower.okFrom allow 18 R (Nat.mul 1024 89) 1024 = true := by decide +kernel
theorem upto90 : SmallLower.okBlocks allow 18 R 90 = true := next part89 upto89
theorem part90 : SmallLower.okFrom allow 18 R (Nat.mul 1024 90) 1024 = true := by decide +kernel
theorem upto91 : SmallLower.okBlocks allow 18 R 91 = true := next part90 upto90
theorem part91 : SmallLower.okFrom allow 18 R (Nat.mul 1024 91) 1024 = true := by decide +kernel
theorem upto92 : SmallLower.okBlocks allow 18 R 92 = true := next part91 upto91
theorem part92 : SmallLower.okFrom allow 18 R (Nat.mul 1024 92) 1024 = true := by decide +kernel
theorem upto93 : SmallLower.okBlocks allow 18 R 93 = true := next part92 upto92
theorem part93 : SmallLower.okFrom allow 18 R (Nat.mul 1024 93) 1024 = true := by decide +kernel
theorem upto94 : SmallLower.okBlocks allow 18 R 94 = true := next part93 upto93
theorem part94 : SmallLower.okFrom allow 18 R (Nat.mul 1024 94) 1024 = true := by decide +kernel
theorem upto95 : SmallLower.okBlocks allow 18 R 95 = true := next part94 upto94
theorem part95 : SmallLower.okFrom allow 18 R (Nat.mul 1024 95) 1024 = true := by decide +kernel
theorem upto96 : SmallLower.okBlocks allow 18 R 96 = true := next part95 upto95
theorem part96 : SmallLower.okFrom allow 18 R (Nat.mul 1024 96) 1024 = true := by decide +kernel
theorem upto97 : SmallLower.okBlocks allow 18 R 97 = true := next part96 upto96
theorem part97 : SmallLower.okFrom allow 18 R (Nat.mul 1024 97) 1024 = true := by decide +kernel
theorem upto98 : SmallLower.okBlocks allow 18 R 98 = true := next part97 upto97
theorem part98 : SmallLower.okFrom allow 18 R (Nat.mul 1024 98) 1024 = true := by decide +kernel
theorem upto99 : SmallLower.okBlocks allow 18 R 99 = true := next part98 upto98
theorem part99 : SmallLower.okFrom allow 18 R (Nat.mul 1024 99) 1024 = true := by decide +kernel
theorem upto100 : SmallLower.okBlocks allow 18 R 100 = true := next part99 upto99
theorem part100 : SmallLower.okFrom allow 18 R (Nat.mul 1024 100) 1024 = true := by decide +kernel
theorem upto101 : SmallLower.okBlocks allow 18 R 101 = true := next part100 upto100
theorem part101 : SmallLower.okFrom allow 18 R (Nat.mul 1024 101) 1024 = true := by decide +kernel
theorem upto102 : SmallLower.okBlocks allow 18 R 102 = true := next part101 upto101
theorem part102 : SmallLower.okFrom allow 18 R (Nat.mul 1024 102) 1024 = true := by decide +kernel
theorem upto103 : SmallLower.okBlocks allow 18 R 103 = true := next part102 upto102
theorem part103 : SmallLower.okFrom allow 18 R (Nat.mul 1024 103) 1024 = true := by decide +kernel
theorem upto104 : SmallLower.okBlocks allow 18 R 104 = true := next part103 upto103
theorem part104 : SmallLower.okFrom allow 18 R (Nat.mul 1024 104) 1024 = true := by decide +kernel
theorem upto105 : SmallLower.okBlocks allow 18 R 105 = true := next part104 upto104
theorem part105 : SmallLower.okFrom allow 18 R (Nat.mul 1024 105) 1024 = true := by decide +kernel
theorem upto106 : SmallLower.okBlocks allow 18 R 106 = true := next part105 upto105
theorem part106 : SmallLower.okFrom allow 18 R (Nat.mul 1024 106) 1024 = true := by decide +kernel
theorem upto107 : SmallLower.okBlocks allow 18 R 107 = true := next part106 upto106
theorem part107 : SmallLower.okFrom allow 18 R (Nat.mul 1024 107) 1024 = true := by decide +kernel
theorem upto108 : SmallLower.okBlocks allow 18 R 108 = true := next part107 upto107
theorem part108 : SmallLower.okFrom allow 18 R (Nat.mul 1024 108) 1024 = true := by decide +kernel
theorem upto109 : SmallLower.okBlocks allow 18 R 109 = true := next part108 upto108
theorem part109 : SmallLower.okFrom allow 18 R (Nat.mul 1024 109) 1024 = true := by decide +kernel
theorem upto110 : SmallLower.okBlocks allow 18 R 110 = true := next part109 upto109
theorem part110 : SmallLower.okFrom allow 18 R (Nat.mul 1024 110) 1024 = true := by decide +kernel
theorem upto111 : SmallLower.okBlocks allow 18 R 111 = true := next part110 upto110
theorem part111 : SmallLower.okFrom allow 18 R (Nat.mul 1024 111) 1024 = true := by decide +kernel
theorem upto112 : SmallLower.okBlocks allow 18 R 112 = true := next part111 upto111
theorem part112 : SmallLower.okFrom allow 18 R (Nat.mul 1024 112) 1024 = true := by decide +kernel
theorem upto113 : SmallLower.okBlocks allow 18 R 113 = true := next part112 upto112
theorem part113 : SmallLower.okFrom allow 18 R (Nat.mul 1024 113) 1024 = true := by decide +kernel
theorem upto114 : SmallLower.okBlocks allow 18 R 114 = true := next part113 upto113
theorem part114 : SmallLower.okFrom allow 18 R (Nat.mul 1024 114) 1024 = true := by decide +kernel
theorem upto115 : SmallLower.okBlocks allow 18 R 115 = true := next part114 upto114
theorem part115 : SmallLower.okFrom allow 18 R (Nat.mul 1024 115) 1024 = true := by decide +kernel
theorem upto116 : SmallLower.okBlocks allow 18 R 116 = true := next part115 upto115
theorem part116 : SmallLower.okFrom allow 18 R (Nat.mul 1024 116) 1024 = true := by decide +kernel
theorem upto117 : SmallLower.okBlocks allow 18 R 117 = true := next part116 upto116
theorem part117 : SmallLower.okFrom allow 18 R (Nat.mul 1024 117) 1024 = true := by decide +kernel
theorem upto118 : SmallLower.okBlocks allow 18 R 118 = true := next part117 upto117
theorem part118 : SmallLower.okFrom allow 18 R (Nat.mul 1024 118) 1024 = true := by decide +kernel
theorem upto119 : SmallLower.okBlocks allow 18 R 119 = true := next part118 upto118
theorem part119 : SmallLower.okFrom allow 18 R (Nat.mul 1024 119) 1024 = true := by decide +kernel
theorem upto120 : SmallLower.okBlocks allow 18 R 120 = true := next part119 upto119
theorem part120 : SmallLower.okFrom allow 18 R (Nat.mul 1024 120) 1024 = true := by decide +kernel
theorem upto121 : SmallLower.okBlocks allow 18 R 121 = true := next part120 upto120
theorem part121 : SmallLower.okFrom allow 18 R (Nat.mul 1024 121) 1024 = true := by decide +kernel
theorem upto122 : SmallLower.okBlocks allow 18 R 122 = true := next part121 upto121
theorem part122 : SmallLower.okFrom allow 18 R (Nat.mul 1024 122) 1024 = true := by decide +kernel
theorem upto123 : SmallLower.okBlocks allow 18 R 123 = true := next part122 upto122
theorem part123 : SmallLower.okFrom allow 18 R (Nat.mul 1024 123) 1024 = true := by decide +kernel
theorem upto124 : SmallLower.okBlocks allow 18 R 124 = true := next part123 upto123
theorem part124 : SmallLower.okFrom allow 18 R (Nat.mul 1024 124) 1024 = true := by decide +kernel
theorem upto125 : SmallLower.okBlocks allow 18 R 125 = true := next part124 upto124
theorem part125 : SmallLower.okFrom allow 18 R (Nat.mul 1024 125) 1024 = true := by decide +kernel
theorem upto126 : SmallLower.okBlocks allow 18 R 126 = true := next part125 upto125
theorem part126 : SmallLower.okFrom allow 18 R (Nat.mul 1024 126) 1024 = true := by decide +kernel
theorem upto127 : SmallLower.okBlocks allow 18 R 127 = true := next part126 upto126
theorem part127 : SmallLower.okFrom allow 18 R (Nat.mul 1024 127) 1024 = true := by decide +kernel
theorem upto128 : SmallLower.okBlocks allow 18 R 128 = true := next part127 upto127
theorem part128 : SmallLower.okFrom allow 18 R (Nat.mul 1024 128) 1024 = true := by decide +kernel
theorem upto129 : SmallLower.okBlocks allow 18 R 129 = true := next part128 upto128
theorem part129 : SmallLower.okFrom allow 18 R (Nat.mul 1024 129) 1024 = true := by decide +kernel
theorem upto130 : SmallLower.okBlocks allow 18 R 130 = true := next part129 upto129
theorem part130 : SmallLower.okFrom allow 18 R (Nat.mul 1024 130) 1024 = true := by decide +kernel
theorem upto131 : SmallLower.okBlocks allow 18 R 131 = true := next part130 upto130
theorem part131 : SmallLower.okFrom allow 18 R (Nat.mul 1024 131) 1024 = true := by decide +kernel
theorem upto132 : SmallLower.okBlocks allow 18 R 132 = true := next part131 upto131
theorem part132 : SmallLower.okFrom allow 18 R (Nat.mul 1024 132) 1024 = true := by decide +kernel
theorem upto133 : SmallLower.okBlocks allow 18 R 133 = true := next part132 upto132
theorem part133 : SmallLower.okFrom allow 18 R (Nat.mul 1024 133) 1024 = true := by decide +kernel
theorem upto134 : SmallLower.okBlocks allow 18 R 134 = true := next part133 upto133
theorem part134 : SmallLower.okFrom allow 18 R (Nat.mul 1024 134) 1024 = true := by decide +kernel
theorem upto135 : SmallLower.okBlocks allow 18 R 135 = true := next part134 upto134
theorem part135 : SmallLower.okFrom allow 18 R (Nat.mul 1024 135) 1024 = true := by decide +kernel
theorem upto136 : SmallLower.okBlocks allow 18 R 136 = true := next part135 upto135
theorem part136 : SmallLower.okFrom allow 18 R (Nat.mul 1024 136) 1024 = true := by decide +kernel
theorem upto137 : SmallLower.okBlocks allow 18 R 137 = true := next part136 upto136
theorem part137 : SmallLower.okFrom allow 18 R (Nat.mul 1024 137) 1024 = true := by decide +kernel
theorem upto138 : SmallLower.okBlocks allow 18 R 138 = true := next part137 upto137
theorem part138 : SmallLower.okFrom allow 18 R (Nat.mul 1024 138) 1024 = true := by decide +kernel
theorem upto139 : SmallLower.okBlocks allow 18 R 139 = true := next part138 upto138
theorem part139 : SmallLower.okFrom allow 18 R (Nat.mul 1024 139) 1024 = true := by decide +kernel
theorem upto140 : SmallLower.okBlocks allow 18 R 140 = true := next part139 upto139
theorem part140 : SmallLower.okFrom allow 18 R (Nat.mul 1024 140) 1024 = true := by decide +kernel
theorem upto141 : SmallLower.okBlocks allow 18 R 141 = true := next part140 upto140
theorem part141 : SmallLower.okFrom allow 18 R (Nat.mul 1024 141) 1024 = true := by decide +kernel
theorem upto142 : SmallLower.okBlocks allow 18 R 142 = true := next part141 upto141
theorem part142 : SmallLower.okFrom allow 18 R (Nat.mul 1024 142) 1024 = true := by decide +kernel
theorem upto143 : SmallLower.okBlocks allow 18 R 143 = true := next part142 upto142
theorem part143 : SmallLower.okFrom allow 18 R (Nat.mul 1024 143) 1024 = true := by decide +kernel
theorem upto144 : SmallLower.okBlocks allow 18 R 144 = true := next part143 upto143
theorem part144 : SmallLower.okFrom allow 18 R (Nat.mul 1024 144) 1024 = true := by decide +kernel
theorem upto145 : SmallLower.okBlocks allow 18 R 145 = true := next part144 upto144
theorem part145 : SmallLower.okFrom allow 18 R (Nat.mul 1024 145) 1024 = true := by decide +kernel
theorem upto146 : SmallLower.okBlocks allow 18 R 146 = true := next part145 upto145
theorem part146 : SmallLower.okFrom allow 18 R (Nat.mul 1024 146) 1024 = true := by decide +kernel
theorem upto147 : SmallLower.okBlocks allow 18 R 147 = true := next part146 upto146
theorem part147 : SmallLower.okFrom allow 18 R (Nat.mul 1024 147) 1024 = true := by decide +kernel
theorem upto148 : SmallLower.okBlocks allow 18 R 148 = true := next part147 upto147
theorem part148 : SmallLower.okFrom allow 18 R (Nat.mul 1024 148) 1024 = true := by decide +kernel
theorem upto149 : SmallLower.okBlocks allow 18 R 149 = true := next part148 upto148
theorem part149 : SmallLower.okFrom allow 18 R (Nat.mul 1024 149) 1024 = true := by decide +kernel
theorem upto150 : SmallLower.okBlocks allow 18 R 150 = true := next part149 upto149
theorem part150 : SmallLower.okFrom allow 18 R (Nat.mul 1024 150) 1024 = true := by decide +kernel
theorem upto151 : SmallLower.okBlocks allow 18 R 151 = true := next part150 upto150
theorem part151 : SmallLower.okFrom allow 18 R (Nat.mul 1024 151) 1024 = true := by decide +kernel
theorem upto152 : SmallLower.okBlocks allow 18 R 152 = true := next part151 upto151
theorem part152 : SmallLower.okFrom allow 18 R (Nat.mul 1024 152) 1024 = true := by decide +kernel
theorem upto153 : SmallLower.okBlocks allow 18 R 153 = true := next part152 upto152
theorem part153 : SmallLower.okFrom allow 18 R (Nat.mul 1024 153) 1024 = true := by decide +kernel
theorem upto154 : SmallLower.okBlocks allow 18 R 154 = true := next part153 upto153
theorem part154 : SmallLower.okFrom allow 18 R (Nat.mul 1024 154) 1024 = true := by decide +kernel
theorem upto155 : SmallLower.okBlocks allow 18 R 155 = true := next part154 upto154
theorem part155 : SmallLower.okFrom allow 18 R (Nat.mul 1024 155) 1024 = true := by decide +kernel
theorem upto156 : SmallLower.okBlocks allow 18 R 156 = true := next part155 upto155
theorem part156 : SmallLower.okFrom allow 18 R (Nat.mul 1024 156) 1024 = true := by decide +kernel
theorem upto157 : SmallLower.okBlocks allow 18 R 157 = true := next part156 upto156
theorem part157 : SmallLower.okFrom allow 18 R (Nat.mul 1024 157) 1024 = true := by decide +kernel
theorem upto158 : SmallLower.okBlocks allow 18 R 158 = true := next part157 upto157
theorem part158 : SmallLower.okFrom allow 18 R (Nat.mul 1024 158) 1024 = true := by decide +kernel
theorem upto159 : SmallLower.okBlocks allow 18 R 159 = true := next part158 upto158
theorem part159 : SmallLower.okFrom allow 18 R (Nat.mul 1024 159) 1024 = true := by decide +kernel
theorem upto160 : SmallLower.okBlocks allow 18 R 160 = true := next part159 upto159
theorem part160 : SmallLower.okFrom allow 18 R (Nat.mul 1024 160) 1024 = true := by decide +kernel
theorem upto161 : SmallLower.okBlocks allow 18 R 161 = true := next part160 upto160
theorem part161 : SmallLower.okFrom allow 18 R (Nat.mul 1024 161) 1024 = true := by decide +kernel
theorem upto162 : SmallLower.okBlocks allow 18 R 162 = true := next part161 upto161
theorem part162 : SmallLower.okFrom allow 18 R (Nat.mul 1024 162) 1024 = true := by decide +kernel
theorem upto163 : SmallLower.okBlocks allow 18 R 163 = true := next part162 upto162
theorem part163 : SmallLower.okFrom allow 18 R (Nat.mul 1024 163) 1024 = true := by decide +kernel
theorem upto164 : SmallLower.okBlocks allow 18 R 164 = true := next part163 upto163
theorem part164 : SmallLower.okFrom allow 18 R (Nat.mul 1024 164) 1024 = true := by decide +kernel
theorem upto165 : SmallLower.okBlocks allow 18 R 165 = true := next part164 upto164
theorem part165 : SmallLower.okFrom allow 18 R (Nat.mul 1024 165) 1024 = true := by decide +kernel
theorem upto166 : SmallLower.okBlocks allow 18 R 166 = true := next part165 upto165
theorem part166 : SmallLower.okFrom allow 18 R (Nat.mul 1024 166) 1024 = true := by decide +kernel
theorem upto167 : SmallLower.okBlocks allow 18 R 167 = true := next part166 upto166
theorem part167 : SmallLower.okFrom allow 18 R (Nat.mul 1024 167) 1024 = true := by decide +kernel
theorem upto168 : SmallLower.okBlocks allow 18 R 168 = true := next part167 upto167
theorem part168 : SmallLower.okFrom allow 18 R (Nat.mul 1024 168) 1024 = true := by decide +kernel
theorem upto169 : SmallLower.okBlocks allow 18 R 169 = true := next part168 upto168
theorem part169 : SmallLower.okFrom allow 18 R (Nat.mul 1024 169) 1024 = true := by decide +kernel
theorem upto170 : SmallLower.okBlocks allow 18 R 170 = true := next part169 upto169
theorem part170 : SmallLower.okFrom allow 18 R (Nat.mul 1024 170) 1024 = true := by decide +kernel
theorem upto171 : SmallLower.okBlocks allow 18 R 171 = true := next part170 upto170
theorem part171 : SmallLower.okFrom allow 18 R (Nat.mul 1024 171) 1024 = true := by decide +kernel
theorem upto172 : SmallLower.okBlocks allow 18 R 172 = true := next part171 upto171
theorem part172 : SmallLower.okFrom allow 18 R (Nat.mul 1024 172) 1024 = true := by decide +kernel
theorem upto173 : SmallLower.okBlocks allow 18 R 173 = true := next part172 upto172
theorem part173 : SmallLower.okFrom allow 18 R (Nat.mul 1024 173) 1024 = true := by decide +kernel
theorem upto174 : SmallLower.okBlocks allow 18 R 174 = true := next part173 upto173
theorem part174 : SmallLower.okFrom allow 18 R (Nat.mul 1024 174) 1024 = true := by decide +kernel
theorem upto175 : SmallLower.okBlocks allow 18 R 175 = true := next part174 upto174
theorem part175 : SmallLower.okFrom allow 18 R (Nat.mul 1024 175) 1024 = true := by decide +kernel
theorem upto176 : SmallLower.okBlocks allow 18 R 176 = true := next part175 upto175
theorem part176 : SmallLower.okFrom allow 18 R (Nat.mul 1024 176) 1024 = true := by decide +kernel
theorem upto177 : SmallLower.okBlocks allow 18 R 177 = true := next part176 upto176
theorem part177 : SmallLower.okFrom allow 18 R (Nat.mul 1024 177) 1024 = true := by decide +kernel
theorem upto178 : SmallLower.okBlocks allow 18 R 178 = true := next part177 upto177
theorem part178 : SmallLower.okFrom allow 18 R (Nat.mul 1024 178) 1024 = true := by decide +kernel
theorem upto179 : SmallLower.okBlocks allow 18 R 179 = true := next part178 upto178
theorem part179 : SmallLower.okFrom allow 18 R (Nat.mul 1024 179) 1024 = true := by decide +kernel
theorem upto180 : SmallLower.okBlocks allow 18 R 180 = true := next part179 upto179
theorem part180 : SmallLower.okFrom allow 18 R (Nat.mul 1024 180) 1024 = true := by decide +kernel
theorem upto181 : SmallLower.okBlocks allow 18 R 181 = true := next part180 upto180
theorem part181 : SmallLower.okFrom allow 18 R (Nat.mul 1024 181) 1024 = true := by decide +kernel
theorem upto182 : SmallLower.okBlocks allow 18 R 182 = true := next part181 upto181
theorem part182 : SmallLower.okFrom allow 18 R (Nat.mul 1024 182) 1024 = true := by decide +kernel
theorem upto183 : SmallLower.okBlocks allow 18 R 183 = true := next part182 upto182
theorem part183 : SmallLower.okFrom allow 18 R (Nat.mul 1024 183) 1024 = true := by decide +kernel
theorem upto184 : SmallLower.okBlocks allow 18 R 184 = true := next part183 upto183
theorem part184 : SmallLower.okFrom allow 18 R (Nat.mul 1024 184) 1024 = true := by decide +kernel
theorem upto185 : SmallLower.okBlocks allow 18 R 185 = true := next part184 upto184
theorem part185 : SmallLower.okFrom allow 18 R (Nat.mul 1024 185) 1024 = true := by decide +kernel
theorem upto186 : SmallLower.okBlocks allow 18 R 186 = true := next part185 upto185
theorem part186 : SmallLower.okFrom allow 18 R (Nat.mul 1024 186) 1024 = true := by decide +kernel
theorem upto187 : SmallLower.okBlocks allow 18 R 187 = true := next part186 upto186
theorem part187 : SmallLower.okFrom allow 18 R (Nat.mul 1024 187) 1024 = true := by decide +kernel
theorem upto188 : SmallLower.okBlocks allow 18 R 188 = true := next part187 upto187
theorem part188 : SmallLower.okFrom allow 18 R (Nat.mul 1024 188) 1024 = true := by decide +kernel
theorem upto189 : SmallLower.okBlocks allow 18 R 189 = true := next part188 upto188
theorem part189 : SmallLower.okFrom allow 18 R (Nat.mul 1024 189) 1024 = true := by decide +kernel
theorem upto190 : SmallLower.okBlocks allow 18 R 190 = true := next part189 upto189
theorem part190 : SmallLower.okFrom allow 18 R (Nat.mul 1024 190) 1024 = true := by decide +kernel
theorem upto191 : SmallLower.okBlocks allow 18 R 191 = true := next part190 upto190
theorem part191 : SmallLower.okFrom allow 18 R (Nat.mul 1024 191) 1024 = true := by decide +kernel
theorem upto192 : SmallLower.okBlocks allow 18 R 192 = true := next part191 upto191
theorem part192 : SmallLower.okFrom allow 18 R (Nat.mul 1024 192) 1024 = true := by decide +kernel
theorem upto193 : SmallLower.okBlocks allow 18 R 193 = true := next part192 upto192
theorem part193 : SmallLower.okFrom allow 18 R (Nat.mul 1024 193) 1024 = true := by decide +kernel
theorem upto194 : SmallLower.okBlocks allow 18 R 194 = true := next part193 upto193
theorem part194 : SmallLower.okFrom allow 18 R (Nat.mul 1024 194) 1024 = true := by decide +kernel
theorem upto195 : SmallLower.okBlocks allow 18 R 195 = true := next part194 upto194
theorem part195 : SmallLower.okFrom allow 18 R (Nat.mul 1024 195) 1024 = true := by decide +kernel
theorem upto196 : SmallLower.okBlocks allow 18 R 196 = true := next part195 upto195
theorem part196 : SmallLower.okFrom allow 18 R (Nat.mul 1024 196) 1024 = true := by decide +kernel
theorem upto197 : SmallLower.okBlocks allow 18 R 197 = true := next part196 upto196
theorem part197 : SmallLower.okFrom allow 18 R (Nat.mul 1024 197) 1024 = true := by decide +kernel
theorem upto198 : SmallLower.okBlocks allow 18 R 198 = true := next part197 upto197
theorem part198 : SmallLower.okFrom allow 18 R (Nat.mul 1024 198) 1024 = true := by decide +kernel
theorem upto199 : SmallLower.okBlocks allow 18 R 199 = true := next part198 upto198
theorem part199 : SmallLower.okFrom allow 18 R (Nat.mul 1024 199) 1024 = true := by decide +kernel
theorem upto200 : SmallLower.okBlocks allow 18 R 200 = true := next part199 upto199
theorem part200 : SmallLower.okFrom allow 18 R (Nat.mul 1024 200) 1024 = true := by decide +kernel
theorem upto201 : SmallLower.okBlocks allow 18 R 201 = true := next part200 upto200
theorem part201 : SmallLower.okFrom allow 18 R (Nat.mul 1024 201) 1024 = true := by decide +kernel
theorem upto202 : SmallLower.okBlocks allow 18 R 202 = true := next part201 upto201
theorem part202 : SmallLower.okFrom allow 18 R (Nat.mul 1024 202) 1024 = true := by decide +kernel
theorem upto203 : SmallLower.okBlocks allow 18 R 203 = true := next part202 upto202
theorem part203 : SmallLower.okFrom allow 18 R (Nat.mul 1024 203) 1024 = true := by decide +kernel
theorem upto204 : SmallLower.okBlocks allow 18 R 204 = true := next part203 upto203
theorem part204 : SmallLower.okFrom allow 18 R (Nat.mul 1024 204) 1024 = true := by decide +kernel
theorem upto205 : SmallLower.okBlocks allow 18 R 205 = true := next part204 upto204
theorem part205 : SmallLower.okFrom allow 18 R (Nat.mul 1024 205) 1024 = true := by decide +kernel
theorem upto206 : SmallLower.okBlocks allow 18 R 206 = true := next part205 upto205
theorem part206 : SmallLower.okFrom allow 18 R (Nat.mul 1024 206) 1024 = true := by decide +kernel
theorem upto207 : SmallLower.okBlocks allow 18 R 207 = true := next part206 upto206
theorem part207 : SmallLower.okFrom allow 18 R (Nat.mul 1024 207) 1024 = true := by decide +kernel
theorem upto208 : SmallLower.okBlocks allow 18 R 208 = true := next part207 upto207
theorem part208 : SmallLower.okFrom allow 18 R (Nat.mul 1024 208) 1024 = true := by decide +kernel
theorem upto209 : SmallLower.okBlocks allow 18 R 209 = true := next part208 upto208
theorem part209 : SmallLower.okFrom allow 18 R (Nat.mul 1024 209) 1024 = true := by decide +kernel
theorem upto210 : SmallLower.okBlocks allow 18 R 210 = true := next part209 upto209
theorem part210 : SmallLower.okFrom allow 18 R (Nat.mul 1024 210) 1024 = true := by decide +kernel
theorem upto211 : SmallLower.okBlocks allow 18 R 211 = true := next part210 upto210
theorem part211 : SmallLower.okFrom allow 18 R (Nat.mul 1024 211) 1024 = true := by decide +kernel
theorem upto212 : SmallLower.okBlocks allow 18 R 212 = true := next part211 upto211
theorem part212 : SmallLower.okFrom allow 18 R (Nat.mul 1024 212) 1024 = true := by decide +kernel
theorem upto213 : SmallLower.okBlocks allow 18 R 213 = true := next part212 upto212
theorem part213 : SmallLower.okFrom allow 18 R (Nat.mul 1024 213) 1024 = true := by decide +kernel
theorem upto214 : SmallLower.okBlocks allow 18 R 214 = true := next part213 upto213
theorem part214 : SmallLower.okFrom allow 18 R (Nat.mul 1024 214) 1024 = true := by decide +kernel
theorem upto215 : SmallLower.okBlocks allow 18 R 215 = true := next part214 upto214
theorem part215 : SmallLower.okFrom allow 18 R (Nat.mul 1024 215) 1024 = true := by decide +kernel
theorem upto216 : SmallLower.okBlocks allow 18 R 216 = true := next part215 upto215
theorem part216 : SmallLower.okFrom allow 18 R (Nat.mul 1024 216) 1024 = true := by decide +kernel
theorem upto217 : SmallLower.okBlocks allow 18 R 217 = true := next part216 upto216
theorem part217 : SmallLower.okFrom allow 18 R (Nat.mul 1024 217) 1024 = true := by decide +kernel
theorem upto218 : SmallLower.okBlocks allow 18 R 218 = true := next part217 upto217
theorem part218 : SmallLower.okFrom allow 18 R (Nat.mul 1024 218) 1024 = true := by decide +kernel
theorem upto219 : SmallLower.okBlocks allow 18 R 219 = true := next part218 upto218
theorem part219 : SmallLower.okFrom allow 18 R (Nat.mul 1024 219) 1024 = true := by decide +kernel
theorem upto220 : SmallLower.okBlocks allow 18 R 220 = true := next part219 upto219
theorem part220 : SmallLower.okFrom allow 18 R (Nat.mul 1024 220) 1024 = true := by decide +kernel
theorem upto221 : SmallLower.okBlocks allow 18 R 221 = true := next part220 upto220
theorem part221 : SmallLower.okFrom allow 18 R (Nat.mul 1024 221) 1024 = true := by decide +kernel
theorem upto222 : SmallLower.okBlocks allow 18 R 222 = true := next part221 upto221
theorem part222 : SmallLower.okFrom allow 18 R (Nat.mul 1024 222) 1024 = true := by decide +kernel
theorem upto223 : SmallLower.okBlocks allow 18 R 223 = true := next part222 upto222
theorem part223 : SmallLower.okFrom allow 18 R (Nat.mul 1024 223) 1024 = true := by decide +kernel
theorem upto224 : SmallLower.okBlocks allow 18 R 224 = true := next part223 upto223
theorem part224 : SmallLower.okFrom allow 18 R (Nat.mul 1024 224) 1024 = true := by decide +kernel
theorem upto225 : SmallLower.okBlocks allow 18 R 225 = true := next part224 upto224
theorem part225 : SmallLower.okFrom allow 18 R (Nat.mul 1024 225) 1024 = true := by decide +kernel
theorem upto226 : SmallLower.okBlocks allow 18 R 226 = true := next part225 upto225
theorem part226 : SmallLower.okFrom allow 18 R (Nat.mul 1024 226) 1024 = true := by decide +kernel
theorem upto227 : SmallLower.okBlocks allow 18 R 227 = true := next part226 upto226
theorem part227 : SmallLower.okFrom allow 18 R (Nat.mul 1024 227) 1024 = true := by decide +kernel
theorem upto228 : SmallLower.okBlocks allow 18 R 228 = true := next part227 upto227
theorem part228 : SmallLower.okFrom allow 18 R (Nat.mul 1024 228) 1024 = true := by decide +kernel
theorem upto229 : SmallLower.okBlocks allow 18 R 229 = true := next part228 upto228
theorem part229 : SmallLower.okFrom allow 18 R (Nat.mul 1024 229) 1024 = true := by decide +kernel
theorem upto230 : SmallLower.okBlocks allow 18 R 230 = true := next part229 upto229
theorem part230 : SmallLower.okFrom allow 18 R (Nat.mul 1024 230) 1024 = true := by decide +kernel
theorem upto231 : SmallLower.okBlocks allow 18 R 231 = true := next part230 upto230
theorem part231 : SmallLower.okFrom allow 18 R (Nat.mul 1024 231) 1024 = true := by decide +kernel
theorem upto232 : SmallLower.okBlocks allow 18 R 232 = true := next part231 upto231
theorem part232 : SmallLower.okFrom allow 18 R (Nat.mul 1024 232) 1024 = true := by decide +kernel
theorem upto233 : SmallLower.okBlocks allow 18 R 233 = true := next part232 upto232
theorem part233 : SmallLower.okFrom allow 18 R (Nat.mul 1024 233) 1024 = true := by decide +kernel
theorem upto234 : SmallLower.okBlocks allow 18 R 234 = true := next part233 upto233
theorem part234 : SmallLower.okFrom allow 18 R (Nat.mul 1024 234) 1024 = true := by decide +kernel
theorem upto235 : SmallLower.okBlocks allow 18 R 235 = true := next part234 upto234
theorem part235 : SmallLower.okFrom allow 18 R (Nat.mul 1024 235) 1024 = true := by decide +kernel
theorem upto236 : SmallLower.okBlocks allow 18 R 236 = true := next part235 upto235
theorem part236 : SmallLower.okFrom allow 18 R (Nat.mul 1024 236) 1024 = true := by decide +kernel
theorem upto237 : SmallLower.okBlocks allow 18 R 237 = true := next part236 upto236
theorem part237 : SmallLower.okFrom allow 18 R (Nat.mul 1024 237) 1024 = true := by decide +kernel
theorem upto238 : SmallLower.okBlocks allow 18 R 238 = true := next part237 upto237
theorem part238 : SmallLower.okFrom allow 18 R (Nat.mul 1024 238) 1024 = true := by decide +kernel
theorem upto239 : SmallLower.okBlocks allow 18 R 239 = true := next part238 upto238
theorem part239 : SmallLower.okFrom allow 18 R (Nat.mul 1024 239) 1024 = true := by decide +kernel
theorem upto240 : SmallLower.okBlocks allow 18 R 240 = true := next part239 upto239
theorem part240 : SmallLower.okFrom allow 18 R (Nat.mul 1024 240) 1024 = true := by decide +kernel
theorem upto241 : SmallLower.okBlocks allow 18 R 241 = true := next part240 upto240
theorem part241 : SmallLower.okFrom allow 18 R (Nat.mul 1024 241) 1024 = true := by decide +kernel
theorem upto242 : SmallLower.okBlocks allow 18 R 242 = true := next part241 upto241
theorem part242 : SmallLower.okFrom allow 18 R (Nat.mul 1024 242) 1024 = true := by decide +kernel
theorem upto243 : SmallLower.okBlocks allow 18 R 243 = true := next part242 upto242
theorem part243 : SmallLower.okFrom allow 18 R (Nat.mul 1024 243) 1024 = true := by decide +kernel
theorem upto244 : SmallLower.okBlocks allow 18 R 244 = true := next part243 upto243
theorem part244 : SmallLower.okFrom allow 18 R (Nat.mul 1024 244) 1024 = true := by decide +kernel
theorem upto245 : SmallLower.okBlocks allow 18 R 245 = true := next part244 upto244
theorem part245 : SmallLower.okFrom allow 18 R (Nat.mul 1024 245) 1024 = true := by decide +kernel
theorem upto246 : SmallLower.okBlocks allow 18 R 246 = true := next part245 upto245
theorem part246 : SmallLower.okFrom allow 18 R (Nat.mul 1024 246) 1024 = true := by decide +kernel
theorem upto247 : SmallLower.okBlocks allow 18 R 247 = true := next part246 upto246
theorem part247 : SmallLower.okFrom allow 18 R (Nat.mul 1024 247) 1024 = true := by decide +kernel
theorem upto248 : SmallLower.okBlocks allow 18 R 248 = true := next part247 upto247
theorem part248 : SmallLower.okFrom allow 18 R (Nat.mul 1024 248) 1024 = true := by decide +kernel
theorem upto249 : SmallLower.okBlocks allow 18 R 249 = true := next part248 upto248
theorem part249 : SmallLower.okFrom allow 18 R (Nat.mul 1024 249) 1024 = true := by decide +kernel
theorem upto250 : SmallLower.okBlocks allow 18 R 250 = true := next part249 upto249
theorem part250 : SmallLower.okFrom allow 18 R (Nat.mul 1024 250) 1024 = true := by decide +kernel
theorem upto251 : SmallLower.okBlocks allow 18 R 251 = true := next part250 upto250
theorem part251 : SmallLower.okFrom allow 18 R (Nat.mul 1024 251) 1024 = true := by decide +kernel
theorem upto252 : SmallLower.okBlocks allow 18 R 252 = true := next part251 upto251
theorem part252 : SmallLower.okFrom allow 18 R (Nat.mul 1024 252) 1024 = true := by decide +kernel
theorem upto253 : SmallLower.okBlocks allow 18 R 253 = true := next part252 upto252
theorem part253 : SmallLower.okFrom allow 18 R (Nat.mul 1024 253) 1024 = true := by decide +kernel
theorem upto254 : SmallLower.okBlocks allow 18 R 254 = true := next part253 upto253
theorem part254 : SmallLower.okFrom allow 18 R (Nat.mul 1024 254) 1024 = true := by decide +kernel
theorem upto255 : SmallLower.okBlocks allow 18 R 255 = true := next part254 upto254
theorem part255 : SmallLower.okFrom allow 18 R (Nat.mul 1024 255) 1024 = true := by decide +kernel
theorem upto256 : SmallLower.okBlocks allow 18 R 256 = true := next part255 upto255
theorem all_sets : SmallLower.okBlocks allow 18 R 256 = true := upto256

open scoped Classical in
/-- **A graph on 18 vertices without a clique of 4 vertices, an independent set of 5 vertices or a regular induced subgraph on exactly six vertices.** -/
theorem lower : low.CliqueFree 4 ∧ low.IndepSetFree 5 ∧ ¬ HasReg low 6 := by
  have no : ∀ {S : Finset (Fin 18)}, S.Nonempty → ∀ {d : ℕ}, (∀ v ∈ S, (S.filter (low.Adj v)).card = d) → allow S.card d = false :=
    fun ne _ reg => SmallLower.no_bad (b := 256) low (fun _ _ => Iff.rfl) (by norm_num) (by norm_num) all_sets ne reg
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

end N113.G45

#print axioms N113.G45.lower
