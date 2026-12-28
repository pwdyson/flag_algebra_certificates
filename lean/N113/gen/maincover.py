#!/usr/bin/env python3
"""maincover.py DIR -- DIR/MainCover.lean: the completeness of the main list of windows (up to complements), from the kernel checks in DIR/MainCov0-7.lean."""
import re, sys
d = sys.argv[1]; CNT = [1, 1, 2, 6, 18, 78, 519, 6118]; cov = []
for k in range(8):
    for s, t, off, c in re.findall(r'^theorem cov_(\d+) : okClasses allowMain true cls7 cls8 6118 7 (\d+) \(\(hints7_\d+\.drop (\d+)\)\.take (\d+)\)', open(f'{d}/MainCov{k}.lean').read(), re.M):
        assert s == t; cov.append((int(s), int(c)))
starts = [s for s, _ in cov] + [CNT[6]]
assert starts[0] == 0 and all(0 < b - a <= 2 for a, b in zip(starts, starts[1:]))
with open(f'{d}/MainCover.lean', 'w') as f:
    p = lambda *a: print(*a, file=f)
    p('import N113.Coverage\nimport N113.MainTab')
    for k in range(8): p(f'import N113.MainCov{k}')
    p('''
/-! The main list of windows is complete up to complements. Written by `gen/maincover.py`. -/

namespace N113.Main

set_option maxRecDepth 100000

theorem below {P : ℕ → Prop} {a b : ℕ} (h : ∀ i < a, P i) (h' : ∀ i, a ≤ i → i < b → P i) : ∀ i < b, P i := fun i hi =>
  if q : i < a then h i q else h' i (by omega) hi
''')
    for n in range(1, 7): p(f'theorem small{n} : okClasses allowMain true cls{n} cls{n + 1} {CNT[n]} {n} 0 hints{n} = true := by decide +kernel')
    p('\ntheorem c0 : ∀ i < 0, Settled allowMain true cls7 cls8 6118 7 i := fun i h => absurd h (Nat.not_lt_zero i)')
    for a, b in zip(starts, starts[1:]): p(f'theorem c{b} : ∀ i < {b}, Settled allowMain true cls7 cls8 6118 7 i := below c{a} (okClasses_spec cov_{a})')
    p('''
theorem cov8 {V : Type*} (G : SimpleGraph V) : Cov allowMain true G 8 cls8 6118 := by
  have no : (true = true) → Bad allowMain Gᶜ → Bad allowMain G := fun _ => bad_main_compl
  have all : ∀ {T0 T cnt n c : ℕ} {l : List ℕ}, okClasses allowMain true T0 T cnt n 0 l = true → l.length = c → ∀ i < c, Settled allowMain true T0 T cnt n i :=
    fun h e i hi => okClasses_spec h i (Nat.zero_le _) (by omega)
  have s1 : Cov allowMain true G 1 cls1 1 := Cov.one G (by decide +kernel)''')
    for n in range(1, 7): p(f'  have s{n + 1} := s{n}.step no (by norm_num) (all small{n} (by decide +kernel))')
    p('  exact s7.step no (by norm_num) c519\n\nend N113.Main\n\n#print axioms N113.Main.cov8')
