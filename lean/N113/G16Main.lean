import N113.G16Cls
import N113.G16Join

/-! The upper bound of N_{>=6}(4,5) = 16 under the name that `gen/smallfinal.sh` uses. -/

theorem N113.G16.upper (G : SimpleGraph (Fin 16)) : ¬ G.CliqueFree 4 ∨ ¬ G.IndepSetFree 5 ∨ RegularCert.HasRegGE G 6 := N113.Glue16.upper G
