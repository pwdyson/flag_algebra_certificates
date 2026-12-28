#!/usr/bin/env python3
"""checks46.py OUTDIR -- writes the files of kernel checks OUTDIR/WinCheck<k>.lean and OUTDIR/CovCheck<k>.lean (k < 16; they do not depend on
one another, so they can be compiled side by side) and OUTDIR/Main.lean, which puts them together."""
import sys
out = sys.argv[1]; NB = 16; NW = 10480; NC = 964; CW = 4; CC = 2
BW = NW // NB; BC = -(-NC // NB); win = []; cov = []
for k in range(NB):
    with open(f'{out}/WinCheck{k}.lean', 'w') as f:
        print('import N46.Eval\n\n/-! Kernel checks written by `gen/checks46.py`: windows have a negative score. -/\n\nnamespace N46\n\nset_option maxRecDepth 100000\n', file=f)
        for s in range(k * BW, (k + 1) * BW, CW):
            c = min(CW, (k + 1) * BW - s); win.append((s, c)); print(f'theorem win_{s} : checkFrom {s} {c} = true := by decide +kernel', file=f)
        print('\nend N46', file=f)
    with open(f'{out}/CovCheck{k}.lean', 'w') as f:
        print(f'import N46.CovEval\nimport N46.Hints{k}\n\n/-! Kernel checks written by `gen/checks46.py`: extensions of classes on 7 vertices. -/\n\nnamespace N46\n\nset_option maxRecDepth 100000\n', file=f)
        e = min(NC, (k + 1) * BC)
        for s in range(k * BC, e, CC):
            c = min(CC, e - s); cov.append((s, c, k)); j = s - k * BC
            print(f'theorem cov_{s} : okClasses cls7 winTab numWin 7 {s} ((hints7_{k}.drop {j}).take {c}) = true := by decide +kernel', file=f)
        print('\nend N46', file=f)
with open(f'{out}/Main.lean', 'w') as f:
    p = lambda *a: print(*a, file=f)
    p('import N46.Coverage\nimport N46.InvChecks')
    for k in range(NB): p(f'import N46.WinCheck{k}\nimport N46.CovCheck{k}')
    p('''
/-! `N_6 <= 46`: every graph on 46 or more vertices has a regular induced subgraph on exactly six vertices. Written by `gen/checks46.py`. -/

namespace N46

open RegularCert

set_option maxRecDepth 100000

theorem small_reg : okReg 32768 = true := by decide +kernel
theorem small1 : okClasses cls1 cls2 2 1 0 hints1 = true := by decide +kernel
theorem small2 : okClasses cls2 cls3 4 2 0 hints2 = true := by decide +kernel
theorem small3 : okClasses cls3 cls4 11 3 0 hints3 = true := by decide +kernel
theorem small4 : okClasses cls4 cls5 34 4 0 hints4 = true := by decide +kernel
theorem small5 : okClasses cls5 cls6 148 5 0 hints5 = true := by decide +kernel
''')
    for s in range(0, 148, 4): p(f'theorem small6_{s} : okClasses cls6 cls7 964 6 {s} ((hints6.drop {s}).take 4) = true := by decide +kernel')
    p('''
/-- A property of the numbers below `b`, from one below `a` and one from `a` to `b`. -/
theorem below {P : ℕ → Prop} {a b : ℕ} (h : ∀ i < a, P i) (h' : ∀ i, a ≤ i → i < b → P i) : ∀ i < b, P i := fun i hi =>
  if q : i < a then h i q else h' i (by omega) hi

theorem s0 : ∀ i < 0, Settled cls6 cls7 964 6 i := fun i h => absurd h (Nat.not_lt_zero i)''')
    for s in range(0, 148, 4): p(f'theorem s{s + 4} : ∀ i < {s + 4}, Settled cls6 cls7 964 6 i := below s{s} (okClasses_spec small6_{s})')
    p('''
theorem cov7 (V : Type) (G : SimpleGraph V) : Cov G 7 cls7 964 := by
  have all : ∀ {T0 T cnt n c : ℕ} {l : List ℕ}, okClasses T0 T cnt n 0 l = true → l.length = c → ∀ i < c, Settled T0 T cnt n i :=
    fun h e i hi => okClasses_spec h i (Nat.zero_le _) (by omega)
  exact (((((((Cov.one G).step small_reg (by norm_num) (all small1 rfl)).step small_reg (by norm_num) (all small2 rfl)).step small_reg
    (by norm_num) (all small3 rfl)).step small_reg (by norm_num) (all small4 rfl)).step small_reg (by norm_num) (all small5 rfl)).step
    small_reg (by norm_num) s148)

theorem checkFrom_spec {s n : ℕ} (h : checkFrom s n = true) : ∀ i, s ≤ i → i < s + n → check (win i) = true := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    rw [checkFrom, force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < Nat.succ (s + n) from h2) with hi | rfl
    · exact ih h.2 i h1 hi
    · exact h.1

theorem w0 : ∀ i < 0, check (win i) = true := fun i h => absurd h (Nat.not_lt_zero i)''')
    for s, c in win: p(f'theorem w{s + c} : ∀ i < {s + c}, check (win i) = true := below w{s} (checkFrom_spec win_{s})')
    p('\ntheorem c0 : ∀ i < 0, Settled cls7 winTab numWin 7 i := fun i h => absurd h (Nat.not_lt_zero i)')
    for s, c, k in cov: p(f'theorem c{s + c} : ∀ i < {s + c}, Settled cls7 winTab numWin 7 i := below c{s} (okClasses_spec cov_{s})')
    p('''
theorem on46 (G : SimpleGraph (Fin 46)) : HasReg G 6 := main_of_checks inv small_reg cov7 c964 w10480 G

/-- `N_6 <= 46`. -/
theorem N6_le_46 : ∀ m ≥ 46, ∀ G : SimpleGraph (Fin m), HasReg G 6 := fun _ hm G =>
  (on46 (G.comap (Fin.castLEEmb hm))).of_comap _

end N46

#print axioms N46.N6_le_46''')
