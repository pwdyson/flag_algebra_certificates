#!/usr/bin/env python3
"""mainwin.py DIR -- the kernel checks of the main certificate's windows (DIR/MainWin00-23.lean) and DIR/Final.lean, the theorem N_{>=7} <= host."""
import re, sys
d = sys.argv[1]; NW = 6118; NB = 24; CW = 4; B = -(-NW // NB); win = []
host = int(re.search(r'^def host : Nat := (\d+)$', open(f'{d}/MainVec.lean').read(), re.M).group(1))
for k in range(NB):
    with open(f'{d}/MainWin{k:02d}.lean', 'w') as f:
        print('import N113.MainEval\n\n/-! Kernel checks written by `gen/mainwin.py`: windows have a negative score. -/\n\nnamespace N113.Main\n\nset_option maxRecDepth 100000\n', file=f)
        hi = min(NW, (k + 1) * B)
        for s in range(k * B, hi, CW): win.append((s, min(CW, hi - s))); print(f'theorem win_{s} : checkFrom {s} {min(CW, hi - s)} = true := by decide +kernel', file=f)
        print('\nend N113.Main', file=f)
assert win[0][0] == 0 and all(a + c == b for (a, c), (b, _) in zip(win, win[1:] + [(NW, 0)]))
with open(f'{d}/Final.lean', 'w') as f:
    p = lambda *a: print(*a, file=f)
    p('import N113.In17Main\nimport N113.MainCover\nimport N113.MainScore')
    for k in range(NB): p(f'import N113.MainWin{k:02d}')
    p(f'''
/-! `N_{{>=7}} <= {host}`: all kernel checks together. Written by `gen/mainwin.py`. -/

namespace N113.Main

open RegularCert

theorem checkFrom_spec {{s n : ℕ}} (h : checkFrom s n = true) : ∀ i, s ≤ i → i < s + n → check (N46.entryAt cls8 i) = true := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    rw [checkFrom, N46.force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < Nat.succ (s + n) from h2) with hi | rfl
    · exact ih h.2 i h1 hi
    · exact h.1

theorem w0' : ∀ i < 0, check (N46.entryAt cls8 i) = true := fun i h => absurd h (Nat.not_lt_zero i)''')
    for s, c in win: p(f"theorem w{s + c}' : ∀ i < {s + c}, check (N46.entryAt cls8 i) = true := below w{s}' (checkFrom_spec win_{s})")
    p(f'''
theorem on_host (G : SimpleGraph (Fin host)) : HasRegGE G 7 :=
  main_of_checks (fun G no _ hS => N113.In17.cap16 G no hS) (fun G => cov8 G) w{NW}' G

end N113.Main

/-- **`N_{{>=7}} <= {host}`**: every graph on at least {host} vertices has a regular induced subgraph on seven or more vertices. -/
theorem N113.Nge7_le_{host} : ∀ m ≥ {host}, ∀ G : SimpleGraph (Fin m), RegularCert.HasRegGE G 7 := fun _ hm G =>
  (N113.Main.on_host (G.comap (Fin.castLEEmb hm))).of_comap _

#print axioms N113.Nge7_le_{host}''')
