import N113.G45Cls
import N113.G45Join

/-! The upper bound of N_6(4,5) = 19 under the name that `gen/smallfinal.sh` uses. -/

theorem N113.G45.upper (G : SimpleGraph (Fin 19)) : ¬ G.CliqueFree 4 ∨ ¬ G.IndepSetFree 5 ∨ RegularCert.HasReg G 6 := N113.Glue45.upper G
