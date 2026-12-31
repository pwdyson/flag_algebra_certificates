import N113.EqbV0
import N113.EqbV1
import N113.EqbV2
import N113.EqbV3
import N113.EqbV4
import N113.EqbV5
import N113.EqbV6
import N113.EqbV7
import N113.EqbL0
import N113.EqbL1
import N113.EqbL2
import N113.EqbL3
import N113.EqbL4
import N113.EqbL5
import N113.EqbL6
import N113.EqbL7

/-! The tables of the certificate `Eqb` and their kernel checks; written by `gen/ninetabn.py`. -/

namespace N113.Eqb

open N46 (Tree)

set_option maxRecDepth 100000

def vecs : Tree := (.node (.node (.node V0 V4) (.node V2 V6)) (.node (.node V1 V5) (.node V3 V7)))
def labels : Tree := (.node (.node (.node L0 L4) (.node L2 L6)) (.node (.node L1 L5) (.node L3 L7)))

theorem inv0 : Nine.rowsOk labels 0 128 = true := by decide +kernel
theorem inv1 : Nine.rowsOk labels 128 128 = true := by decide +kernel
theorem inv2 : Nine.rowsOk labels 256 128 = true := by decide +kernel
theorem inv3 : Nine.rowsOk labels 384 128 = true := by decide +kernel
theorem inv4 : Nine.rowsOk labels 512 128 = true := by decide +kernel
theorem inv5 : Nine.rowsOk labels 640 128 = true := by decide +kernel
theorem inv6 : Nine.rowsOk labels 768 128 = true := by decide +kernel
theorem inv7 : Nine.rowsOk labels 896 128 = true := by decide +kernel

theorem good : Nine18.Good labels vecs where
  inv := fun r hr => by
    have h : r / 128 < 8 := by omega
    have h1 : 128 * (r / 128) ≤ r := by omega
    have h2 : r < 128 * (r / 128) + 128 := by omega
    generalize r / 128 = b at h h1 h2
    interval_cases b
    · exact Nine.rowsOk_spec inv0 r h1 h2
    · exact Nine.rowsOk_spec inv1 r h1 h2
    · exact Nine.rowsOk_spec inv2 r h1 h2
    · exact Nine.rowsOk_spec inv3 r h1 h2
    · exact Nine.rowsOk_spec inv4 r h1 h2
    · exact Nine.rowsOk_spec inv5 r h1 h2
    · exact Nine.rowsOk_spec inv6 r h1 h2
    · exact Nine.rowsOk_spec inv7 r h1 h2
  ok := Nine18.okTree_spec (by simp only [vecs, Nine18.okTree, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, Bool.and_self])

end N113.Eqb
