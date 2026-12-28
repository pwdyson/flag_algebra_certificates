#!/usr/bin/env python3
"""capinv.py -- N113/CapInv.lean to stdout: the kernel check that the vector of a flag with four roots does not depend on any order (32 blocks of 1,024 codes)."""
print('''import N46.Flag
import N113.CapVecOk

/-! The kernel check that `vec4N` does not depend on the order of the roots nor on that of the tail; written by `gen/capinv.py`. -/

namespace N113.Cap

open N46 (force force_eq mv mv0 mv1 mv2 mv3)

set_option maxRecDepth 100000

def same (c d : Nat) : Bool :=
  force (Nat.land d 32767) fun d => Nat.beq (label d) (label c) && Nat.beq (vec4.get (Nat.land d 63)) (vec4.get (Nat.land c 63))

def invFrom (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (Nat.add start n) (fun c => same c (mv0 c) && (same c (mv1 c) && (same c (mv2 c) && same c (mv3 c)))) && invFrom start n

theorem same_spec {c d : ℕ} (h : same c d = true) : vec4N (d % 2 ^ 15) = vec4N c := by
  rw [same, force_eq, Bool.and_eq_true] at h
  have e : Nat.land d 32767 = d % 2 ^ 15 := Nat.and_two_pow_sub_one_eq_mod d 15
  rw [e] at h
  unfold vec4N
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

theorem invFrom_spec {s n : ℕ} (h : invFrom s n = true) : ∀ c, s ≤ c → c < s + n → ∀ k, vec4N (mv k c % 2 ^ 15) = vec4N c := by
  induction n with
  | zero => intro c h1 h2; omega
  | succ n ih =>
    rw [invFrom, force_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    intro c h1 h2 k
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show c < Nat.succ (s + n) from h2) with hc | rfl
    · exact ih h.2 c h1 hc k
    · fin_cases k
      · exact same_spec h.1.1
      · exact same_spec h.1.2.1
      · exact same_spec h.1.2.2.1
      · exact same_spec h.1.2.2.2
''')
for b in range(32): print(f'theorem inv{b} : invFrom {1024 * b} 1024 = true := by decide +kernel')
print('''
theorem inv : ∀ c < 2 ^ 15, ∀ k, vec4N (mv k c % 2 ^ 15) = vec4N c := by
  intro c hc k
  have h : c / 1024 < 32 := by omega
  have h1 : 1024 * (c / 1024) ≤ c := by omega
  have h2 : c < 1024 * (c / 1024) + 1024 := by omega
  generalize c / 1024 = b at h h1 h2
  interval_cases b''')
for b in range(32): print(f'  · exact invFrom_spec inv{b} c h1 h2 k')
print('\nend N113.Cap')
