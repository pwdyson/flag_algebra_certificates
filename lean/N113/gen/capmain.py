#!/usr/bin/env python3
"""capmain.py OUTDIR -- the kernel checks of the cap's windows (CapWin<k>.lean, 8 files) and CapMain.lean, which puts all checks of the cap together."""
import sys
out = sys.argv[1]; NW = 1807; NB = 8; CW = 4; CNT = [1, 2, 4, 10, 27, 91, 365, 1807]; B = -(-NW // NB); win = []; cov = []; BC = -(-CNT[6] // NB)
for k in range(NB):
    with open(f'{out}/CapWin{k}.lean', 'w') as f:
        print('import N113.CapEval\n\n/-! Kernel checks written by `gen/capmain.py`: windows of the cap have a negative score. -/\n\nnamespace N113.Cap\n\nset_option maxRecDepth 100000\n', file=f)
        for s in range(k * B, min(NW, (k + 1) * B), CW):
            c = min(CW, min(NW, (k + 1) * B) - s); win.append((s, c)); print(f'theorem win_{s} : checkFrom {s} {c} = true := by decide +kernel', file=f)
        print('\nend N113.Cap', file=f)
    for s in range(k * BC, min(CNT[6], (k + 1) * BC), 2): cov.append((s, min(2, min(CNT[6], (k + 1) * BC) - s)))
with open(f'{out}/CapMain.lean', 'w') as f:
    p = lambda *a: print(*a, file=f)
    p('import N113.CapLogic')
    for k in range(NB): p(f'import N113.CapWin{k}\nimport N113.CapCov{k}')
    p('''
/-! A triangle has at most 17 common non-neighbours: all kernel checks together. Written by `gen/capmain.py`. -/

namespace N113.Cap

open RegularCert

set_option maxRecDepth 100000

theorem below {P : ℕ → Prop} {a b : ℕ} (h : ∀ i < a, P i) (h' : ∀ i, a ≤ i → i < b → P i) : ∀ i < b, P i := fun i hi =>
  if q : i < a then h i q else h' i (by omega) hi
''')
    for n in range(1, 7): p(f'theorem small{n} : okClasses allowCap false cls{n} cls{n + 1} {CNT[n]} {n} 0 hints{n} = true := by decide +kernel')
    p('\ntheorem c0 : ∀ i < 0, Settled allowCap false cls7 cls8 1807 7 i := fun i h => absurd h (Nat.not_lt_zero i)')
    for s, c in cov: p(f'theorem c{s + c} : ∀ i < {s + c}, Settled allowCap false cls7 cls8 1807 7 i := below c{s} (okClasses_spec cov_{s})')
    p('''
theorem cov8 {V : Type*} (G : SimpleGraph V) : Cov allowCap false G 8 cls8 1807 := by
  have no : (false = true) → Bad allowCap Gᶜ → Bad allowCap G := fun h => absurd h (by simp)
  have all : ∀ {T0 T cnt n c : ℕ} {l : List ℕ}, okClasses allowCap false T0 T cnt n 0 l = true → l.length = c → ∀ i < c, Settled allowCap false T0 T cnt n i :=
    fun h e i hi => okClasses_spec h i (Nat.zero_le _) (by omega)
  have s1 : Cov allowCap false G 1 cls1 1 := Cov.one G (by decide +kernel)''')
    for n in range(1, 7): p(f'  have s{n + 1} := s{n}.step no (by norm_num) (all small{n} (by decide +kernel))')
    p('  exact s7.step no (by norm_num) c365')
    p('''
theorem checkFrom_spec {s n : ℕ} (h : checkFrom s n = true) : ∀ i, s ≤ i → i < s + n → check (N46.entryAt cls8 i) = true := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    rw [checkFrom, N46.force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < Nat.succ (s + n) from h2) with hi | rfl
    · exact ih h.2 i h1 hi
    · exact h.1

theorem w0 : ∀ i < 0, check (N46.entryAt cls8 i) = true := fun i h => absurd h (Nat.not_lt_zero i)''')
    for s, c in win: p(f'theorem w{s + c} : ∀ i < {s + c}, check (N46.entryAt cls8 i) = true := below w{s} (checkFrom_spec win_{s})')
    p('''
/-- **A triangle has at most 17 common non-neighbours**, in a graph without a regular induced subgraph on seven or more vertices. -/
theorem cap17 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (no : ¬ HasRegGE G 7) {S : Finset V} (hS : G.IsNClique 3 S) :
    (nonNbr G S).card ≤ 17 := cap17_of_checks (fun H => cov8 H) w1807 G no hS

end N113.Cap

#print axioms N113.Cap.cap17''')
