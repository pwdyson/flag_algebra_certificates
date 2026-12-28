import N113.EqcCheck
import N113.SmallLogic
import N113.EqcCov0
import N113.EqcWin00

/-! Written by `gen/small9.py eq35`. -/

namespace N113.Eqc

open Finset RegularCert
open N46 (HoldsN)

set_option maxRecDepth 100000

theorem small1 : okClasses allow false cls1 cls2 2 1 0 hints1 = true := by decide +kernel
theorem small2 : okClasses allow false cls2 cls3 3 2 0 hints2 = true := by decide +kernel
theorem small3 : okClasses allow false cls3 cls4 7 3 0 hints3 = true := by decide +kernel
theorem small4 : okClasses allow false cls4 cls5 13 4 0 hints4 = true := by decide +kernel
theorem small5 : okClasses allow false cls5 cls6 29 5 0 hints5 = true := by decide +kernel
theorem sm6_0 : okClasses allow false cls6 cls7 58 6 0 ((hints6.drop 0).take 8) = true := by decide +kernel
theorem sm6_8 : okClasses allow false cls6 cls7 58 6 8 ((hints6.drop 8).take 8) = true := by decide +kernel
theorem sm6_16 : okClasses allow false cls6 cls7 58 6 16 ((hints6.drop 16).take 8) = true := by decide +kernel
theorem sm6_24 : okClasses allow false cls6 cls7 58 6 24 ((hints6.drop 24).take 5) = true := by decide +kernel
theorem s6c0 : ∀ i < 0, Settled allow false cls6 cls7 58 6 i := fun i h => absurd h (Nat.not_lt_zero i)
theorem s6c8 : ∀ i < 8, Settled allow false cls6 cls7 58 6 i := below s6c0 (okClasses_spec sm6_0)
theorem s6c16 : ∀ i < 16, Settled allow false cls6 cls7 58 6 i := below s6c8 (okClasses_spec sm6_8)
theorem s6c24 : ∀ i < 24, Settled allow false cls6 cls7 58 6 i := below s6c16 (okClasses_spec sm6_16)
theorem s6c29 : ∀ i < 29, Settled allow false cls6 cls7 58 6 i := below s6c24 (okClasses_spec sm6_24)
theorem sm7_0 : okClasses allow false cls7 cls8 115 7 0 ((hints7.drop 0).take 8) = true := by decide +kernel
theorem sm7_8 : okClasses allow false cls7 cls8 115 7 8 ((hints7.drop 8).take 8) = true := by decide +kernel
theorem sm7_16 : okClasses allow false cls7 cls8 115 7 16 ((hints7.drop 16).take 8) = true := by decide +kernel
theorem sm7_24 : okClasses allow false cls7 cls8 115 7 24 ((hints7.drop 24).take 8) = true := by decide +kernel
theorem sm7_32 : okClasses allow false cls7 cls8 115 7 32 ((hints7.drop 32).take 8) = true := by decide +kernel
theorem sm7_40 : okClasses allow false cls7 cls8 115 7 40 ((hints7.drop 40).take 8) = true := by decide +kernel
theorem sm7_48 : okClasses allow false cls7 cls8 115 7 48 ((hints7.drop 48).take 8) = true := by decide +kernel
theorem sm7_56 : okClasses allow false cls7 cls8 115 7 56 ((hints7.drop 56).take 2) = true := by decide +kernel
theorem s7c0 : ∀ i < 0, Settled allow false cls7 cls8 115 7 i := fun i h => absurd h (Nat.not_lt_zero i)
theorem s7c8 : ∀ i < 8, Settled allow false cls7 cls8 115 7 i := below s7c0 (okClasses_spec sm7_0)
theorem s7c16 : ∀ i < 16, Settled allow false cls7 cls8 115 7 i := below s7c8 (okClasses_spec sm7_8)
theorem s7c24 : ∀ i < 24, Settled allow false cls7 cls8 115 7 i := below s7c16 (okClasses_spec sm7_16)
theorem s7c32 : ∀ i < 32, Settled allow false cls7 cls8 115 7 i := below s7c24 (okClasses_spec sm7_24)
theorem s7c40 : ∀ i < 40, Settled allow false cls7 cls8 115 7 i := below s7c32 (okClasses_spec sm7_32)
theorem s7c48 : ∀ i < 48, Settled allow false cls7 cls8 115 7 i := below s7c40 (okClasses_spec sm7_40)
theorem s7c56 : ∀ i < 56, Settled allow false cls7 cls8 115 7 i := below s7c48 (okClasses_spec sm7_48)
theorem s7c58 : ∀ i < 58, Settled allow false cls7 cls8 115 7 i := below s7c56 (okClasses_spec sm7_56)

theorem c0 : ∀ i < 0, Nine.Settled9 allow false cls8 cls9 134 8 i := fun i h => absurd h (Nat.not_lt_zero i)
theorem c2 : ∀ i < 2, Nine.Settled9 allow false cls8 cls9 134 8 i := below c0 (Nine.okClasses9_spec cov_0)
theorem c4 : ∀ i < 4, Nine.Settled9 allow false cls8 cls9 134 8 i := below c2 (Nine.okClasses9_spec cov_2)
theorem c6 : ∀ i < 6, Nine.Settled9 allow false cls8 cls9 134 8 i := below c4 (Nine.okClasses9_spec cov_4)
theorem c8 : ∀ i < 8, Nine.Settled9 allow false cls8 cls9 134 8 i := below c6 (Nine.okClasses9_spec cov_6)
theorem c10 : ∀ i < 10, Nine.Settled9 allow false cls8 cls9 134 8 i := below c8 (Nine.okClasses9_spec cov_8)
theorem c12 : ∀ i < 12, Nine.Settled9 allow false cls8 cls9 134 8 i := below c10 (Nine.okClasses9_spec cov_10)
theorem c14 : ∀ i < 14, Nine.Settled9 allow false cls8 cls9 134 8 i := below c12 (Nine.okClasses9_spec cov_12)
theorem c16 : ∀ i < 16, Nine.Settled9 allow false cls8 cls9 134 8 i := below c14 (Nine.okClasses9_spec cov_14)
theorem c18 : ∀ i < 18, Nine.Settled9 allow false cls8 cls9 134 8 i := below c16 (Nine.okClasses9_spec cov_16)
theorem c20 : ∀ i < 20, Nine.Settled9 allow false cls8 cls9 134 8 i := below c18 (Nine.okClasses9_spec cov_18)
theorem c22 : ∀ i < 22, Nine.Settled9 allow false cls8 cls9 134 8 i := below c20 (Nine.okClasses9_spec cov_20)
theorem c24 : ∀ i < 24, Nine.Settled9 allow false cls8 cls9 134 8 i := below c22 (Nine.okClasses9_spec cov_22)
theorem c26 : ∀ i < 26, Nine.Settled9 allow false cls8 cls9 134 8 i := below c24 (Nine.okClasses9_spec cov_24)
theorem c28 : ∀ i < 28, Nine.Settled9 allow false cls8 cls9 134 8 i := below c26 (Nine.okClasses9_spec cov_26)
theorem c30 : ∀ i < 30, Nine.Settled9 allow false cls8 cls9 134 8 i := below c28 (Nine.okClasses9_spec cov_28)
theorem c32 : ∀ i < 32, Nine.Settled9 allow false cls8 cls9 134 8 i := below c30 (Nine.okClasses9_spec cov_30)
theorem c34 : ∀ i < 34, Nine.Settled9 allow false cls8 cls9 134 8 i := below c32 (Nine.okClasses9_spec cov_32)
theorem c36 : ∀ i < 36, Nine.Settled9 allow false cls8 cls9 134 8 i := below c34 (Nine.okClasses9_spec cov_34)
theorem c38 : ∀ i < 38, Nine.Settled9 allow false cls8 cls9 134 8 i := below c36 (Nine.okClasses9_spec cov_36)
theorem c40 : ∀ i < 40, Nine.Settled9 allow false cls8 cls9 134 8 i := below c38 (Nine.okClasses9_spec cov_38)
theorem c42 : ∀ i < 42, Nine.Settled9 allow false cls8 cls9 134 8 i := below c40 (Nine.okClasses9_spec cov_40)
theorem c44 : ∀ i < 44, Nine.Settled9 allow false cls8 cls9 134 8 i := below c42 (Nine.okClasses9_spec cov_42)
theorem c46 : ∀ i < 46, Nine.Settled9 allow false cls8 cls9 134 8 i := below c44 (Nine.okClasses9_spec cov_44)
theorem c48 : ∀ i < 48, Nine.Settled9 allow false cls8 cls9 134 8 i := below c46 (Nine.okClasses9_spec cov_46)
theorem c50 : ∀ i < 50, Nine.Settled9 allow false cls8 cls9 134 8 i := below c48 (Nine.okClasses9_spec cov_48)
theorem c52 : ∀ i < 52, Nine.Settled9 allow false cls8 cls9 134 8 i := below c50 (Nine.okClasses9_spec cov_50)
theorem c54 : ∀ i < 54, Nine.Settled9 allow false cls8 cls9 134 8 i := below c52 (Nine.okClasses9_spec cov_52)
theorem c56 : ∀ i < 56, Nine.Settled9 allow false cls8 cls9 134 8 i := below c54 (Nine.okClasses9_spec cov_54)
theorem c58 : ∀ i < 58, Nine.Settled9 allow false cls8 cls9 134 8 i := below c56 (Nine.okClasses9_spec cov_56)
theorem c60 : ∀ i < 60, Nine.Settled9 allow false cls8 cls9 134 8 i := below c58 (Nine.okClasses9_spec cov_58)
theorem c62 : ∀ i < 62, Nine.Settled9 allow false cls8 cls9 134 8 i := below c60 (Nine.okClasses9_spec cov_60)
theorem c64 : ∀ i < 64, Nine.Settled9 allow false cls8 cls9 134 8 i := below c62 (Nine.okClasses9_spec cov_62)
theorem c66 : ∀ i < 66, Nine.Settled9 allow false cls8 cls9 134 8 i := below c64 (Nine.okClasses9_spec cov_64)
theorem c68 : ∀ i < 68, Nine.Settled9 allow false cls8 cls9 134 8 i := below c66 (Nine.okClasses9_spec cov_66)
theorem c70 : ∀ i < 70, Nine.Settled9 allow false cls8 cls9 134 8 i := below c68 (Nine.okClasses9_spec cov_68)
theorem c72 : ∀ i < 72, Nine.Settled9 allow false cls8 cls9 134 8 i := below c70 (Nine.okClasses9_spec cov_70)
theorem c74 : ∀ i < 74, Nine.Settled9 allow false cls8 cls9 134 8 i := below c72 (Nine.okClasses9_spec cov_72)
theorem c76 : ∀ i < 76, Nine.Settled9 allow false cls8 cls9 134 8 i := below c74 (Nine.okClasses9_spec cov_74)
theorem c78 : ∀ i < 78, Nine.Settled9 allow false cls8 cls9 134 8 i := below c76 (Nine.okClasses9_spec cov_76)
theorem c80 : ∀ i < 80, Nine.Settled9 allow false cls8 cls9 134 8 i := below c78 (Nine.okClasses9_spec cov_78)
theorem c82 : ∀ i < 82, Nine.Settled9 allow false cls8 cls9 134 8 i := below c80 (Nine.okClasses9_spec cov_80)
theorem c84 : ∀ i < 84, Nine.Settled9 allow false cls8 cls9 134 8 i := below c82 (Nine.okClasses9_spec cov_82)
theorem c86 : ∀ i < 86, Nine.Settled9 allow false cls8 cls9 134 8 i := below c84 (Nine.okClasses9_spec cov_84)
theorem c88 : ∀ i < 88, Nine.Settled9 allow false cls8 cls9 134 8 i := below c86 (Nine.okClasses9_spec cov_86)
theorem c90 : ∀ i < 90, Nine.Settled9 allow false cls8 cls9 134 8 i := below c88 (Nine.okClasses9_spec cov_88)
theorem c92 : ∀ i < 92, Nine.Settled9 allow false cls8 cls9 134 8 i := below c90 (Nine.okClasses9_spec cov_90)
theorem c94 : ∀ i < 94, Nine.Settled9 allow false cls8 cls9 134 8 i := below c92 (Nine.okClasses9_spec cov_92)
theorem c96 : ∀ i < 96, Nine.Settled9 allow false cls8 cls9 134 8 i := below c94 (Nine.okClasses9_spec cov_94)
theorem c98 : ∀ i < 98, Nine.Settled9 allow false cls8 cls9 134 8 i := below c96 (Nine.okClasses9_spec cov_96)
theorem c100 : ∀ i < 100, Nine.Settled9 allow false cls8 cls9 134 8 i := below c98 (Nine.okClasses9_spec cov_98)
theorem c102 : ∀ i < 102, Nine.Settled9 allow false cls8 cls9 134 8 i := below c100 (Nine.okClasses9_spec cov_100)
theorem c104 : ∀ i < 104, Nine.Settled9 allow false cls8 cls9 134 8 i := below c102 (Nine.okClasses9_spec cov_102)
theorem c106 : ∀ i < 106, Nine.Settled9 allow false cls8 cls9 134 8 i := below c104 (Nine.okClasses9_spec cov_104)
theorem c108 : ∀ i < 108, Nine.Settled9 allow false cls8 cls9 134 8 i := below c106 (Nine.okClasses9_spec cov_106)
theorem c110 : ∀ i < 110, Nine.Settled9 allow false cls8 cls9 134 8 i := below c108 (Nine.okClasses9_spec cov_108)
theorem c112 : ∀ i < 112, Nine.Settled9 allow false cls8 cls9 134 8 i := below c110 (Nine.okClasses9_spec cov_110)
theorem c114 : ∀ i < 114, Nine.Settled9 allow false cls8 cls9 134 8 i := below c112 (Nine.okClasses9_spec cov_112)
theorem c115 : ∀ i < 115, Nine.Settled9 allow false cls8 cls9 134 8 i := below c114 (Nine.okClasses9_spec cov_114)

theorem w0 : ∀ i < 0, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := fun i h => absurd h (Nat.not_lt_zero i)
theorem w4 : ∀ i < 4, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w0 (checkFrom_spec win_0)
theorem w8 : ∀ i < 8, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w4 (checkFrom_spec win_4)
theorem w12 : ∀ i < 12, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w8 (checkFrom_spec win_8)
theorem w16 : ∀ i < 16, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w12 (checkFrom_spec win_12)
theorem w20 : ∀ i < 20, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w16 (checkFrom_spec win_16)
theorem w24 : ∀ i < 24, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w20 (checkFrom_spec win_20)
theorem w28 : ∀ i < 28, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w24 (checkFrom_spec win_24)
theorem w32 : ∀ i < 32, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w28 (checkFrom_spec win_28)
theorem w36 : ∀ i < 36, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w32 (checkFrom_spec win_32)
theorem w40 : ∀ i < 40, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w36 (checkFrom_spec win_36)
theorem w44 : ∀ i < 44, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w40 (checkFrom_spec win_40)
theorem w48 : ∀ i < 48, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w44 (checkFrom_spec win_44)
theorem w52 : ∀ i < 52, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w48 (checkFrom_spec win_48)
theorem w56 : ∀ i < 56, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w52 (checkFrom_spec win_52)
theorem w60 : ∀ i < 60, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w56 (checkFrom_spec win_56)
theorem w64 : ∀ i < 64, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w60 (checkFrom_spec win_60)
theorem w68 : ∀ i < 68, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w64 (checkFrom_spec win_64)
theorem w72 : ∀ i < 72, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w68 (checkFrom_spec win_68)
theorem w76 : ∀ i < 76, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w72 (checkFrom_spec win_72)
theorem w80 : ∀ i < 80, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w76 (checkFrom_spec win_76)
theorem w84 : ∀ i < 84, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w80 (checkFrom_spec win_80)
theorem w88 : ∀ i < 88, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w84 (checkFrom_spec win_84)
theorem w92 : ∀ i < 92, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w88 (checkFrom_spec win_88)
theorem w96 : ∀ i < 96, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w92 (checkFrom_spec win_92)
theorem w100 : ∀ i < 100, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w96 (checkFrom_spec win_96)
theorem w104 : ∀ i < 104, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w100 (checkFrom_spec win_100)
theorem w108 : ∀ i < 108, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w104 (checkFrom_spec win_104)
theorem w112 : ∀ i < 112, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w108 (checkFrom_spec win_108)
theorem w116 : ∀ i < 116, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w112 (checkFrom_spec win_112)
theorem w120 : ∀ i < 120, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w116 (checkFrom_spec win_116)
theorem w124 : ∀ i < 124, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w120 (checkFrom_spec win_120)
theorem w128 : ∀ i < 128, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w124 (checkFrom_spec win_124)
theorem w132 : ∀ i < 132, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w128 (checkFrom_spec win_128)
theorem w134 : ∀ i < 134, Nine12.check labels vecs (Nine.entry9 cls9 i) = true := below w132 (checkFrom_spec win_132)

theorem cov9 {V : Type*} (G : SimpleGraph V) : Nine.Cov9 allow false G 9 cls9 134 := by
  have co : false = true → Bad allow Gᶜ → Bad allow G := fun h => absurd h (by simp)
  have all : ∀ {T0 T cnt n c : ℕ} {l : List ℕ}, okClasses allow false T0 T cnt n 0 l = true → l.length = c → ∀ i < c, Settled allow false T0 T cnt n i :=
    fun h e i hi => okClasses_spec h i (Nat.zero_le _) (by omega)
  have s1 : Cov allow false G 1 cls1 1 := Cov.one G (by decide +kernel)
  have s2 := s1.step co (by norm_num) (all small1 (by decide +kernel))
  have s3 := s2.step co (by norm_num) (all small2 (by decide +kernel))
  have s4 := s3.step co (by norm_num) (all small3 (by decide +kernel))
  have s5 := s4.step co (by norm_num) (all small4 (by decide +kernel))
  have s6 := s5.step co (by norm_num) (all small5 (by decide +kernel))
  have s7 := s6.step co (by norm_num) s6c29
  have s8 := s7.step co (by norm_num) s7c58
  exact Nine.step9 co (by norm_num) s8 c115

theorem bad (H : SimpleGraph (Fin 12)) : Bad allow H := by
  obtain ⟨U, hU, pos⟩ := Nine12.exists_window labels vecs H
  have cU := (mem_powersetCard.1 hU).2
  let e : Fin 9 → Fin 12 := fun i => U.orderEmbOfFin cU i
  have ran : ∀ v, (∃ x, e x = v) ↔ v ∈ U := fun v => by
    have := U.range_orderEmbOfFin cU
    rw [← mem_coe, ← this]; rfl
  rcases cov9 H e (U.orderEmbOfFin cU).injective with r | ⟨i, hi, e', inj, h1, -, h2⟩ | ⟨h, -⟩
  · exact r
  · have img : univ.image e' = U := by
      ext v; rw [← ran v, ← h1 v]; simp
    have := Nine12.score_neg good inj h2 (w134 i hi)
    rw [img] at this
    exact absurd pos (not_le.2 this)
  · exact absurd h (by simp)

/-- **Every graph on 12 vertices has a clique of 3 vertices, an independent set of 5 vertices or a regular induced subgraph on exactly six vertices.** -/
theorem upper (H : SimpleGraph (Fin 12)) : ¬ H.CliqueFree 3 ∨ ¬ H.IndepSetFree 5 ∨ HasReg H 6 := by
  obtain ⟨S, d, a, r⟩ := bad H
  exact Small.eq35 S d a (fun v hv => by convert r v hv)

end N113.Eqc

#print axioms N113.Eqc.upper
