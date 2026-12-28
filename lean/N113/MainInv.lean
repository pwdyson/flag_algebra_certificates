import N46.Flag
import N113.MainVecOk

/-! The kernel check that `vec4N` does not depend on the order of the roots nor on that of the tail; written by `gen/maininv.py`. -/

namespace N113.Main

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

theorem inv0 : invFrom 0 1024 = true := by decide +kernel
theorem inv1 : invFrom 1024 1024 = true := by decide +kernel
theorem inv2 : invFrom 2048 1024 = true := by decide +kernel
theorem inv3 : invFrom 3072 1024 = true := by decide +kernel
theorem inv4 : invFrom 4096 1024 = true := by decide +kernel
theorem inv5 : invFrom 5120 1024 = true := by decide +kernel
theorem inv6 : invFrom 6144 1024 = true := by decide +kernel
theorem inv7 : invFrom 7168 1024 = true := by decide +kernel
theorem inv8 : invFrom 8192 1024 = true := by decide +kernel
theorem inv9 : invFrom 9216 1024 = true := by decide +kernel
theorem inv10 : invFrom 10240 1024 = true := by decide +kernel
theorem inv11 : invFrom 11264 1024 = true := by decide +kernel
theorem inv12 : invFrom 12288 1024 = true := by decide +kernel
theorem inv13 : invFrom 13312 1024 = true := by decide +kernel
theorem inv14 : invFrom 14336 1024 = true := by decide +kernel
theorem inv15 : invFrom 15360 1024 = true := by decide +kernel
theorem inv16 : invFrom 16384 1024 = true := by decide +kernel
theorem inv17 : invFrom 17408 1024 = true := by decide +kernel
theorem inv18 : invFrom 18432 1024 = true := by decide +kernel
theorem inv19 : invFrom 19456 1024 = true := by decide +kernel
theorem inv20 : invFrom 20480 1024 = true := by decide +kernel
theorem inv21 : invFrom 21504 1024 = true := by decide +kernel
theorem inv22 : invFrom 22528 1024 = true := by decide +kernel
theorem inv23 : invFrom 23552 1024 = true := by decide +kernel
theorem inv24 : invFrom 24576 1024 = true := by decide +kernel
theorem inv25 : invFrom 25600 1024 = true := by decide +kernel
theorem inv26 : invFrom 26624 1024 = true := by decide +kernel
theorem inv27 : invFrom 27648 1024 = true := by decide +kernel
theorem inv28 : invFrom 28672 1024 = true := by decide +kernel
theorem inv29 : invFrom 29696 1024 = true := by decide +kernel
theorem inv30 : invFrom 30720 1024 = true := by decide +kernel
theorem inv31 : invFrom 31744 1024 = true := by decide +kernel

theorem inv : ∀ c < 2 ^ 15, ∀ k, vec4N (mv k c % 2 ^ 15) = vec4N c := by
  intro c hc k
  have h : c / 1024 < 32 := by omega
  have h1 : 1024 * (c / 1024) ≤ c := by omega
  have h2 : c < 1024 * (c / 1024) + 1024 := by omega
  generalize c / 1024 = b at h h1 h2
  interval_cases b
  · exact invFrom_spec inv0 c h1 h2 k
  · exact invFrom_spec inv1 c h1 h2 k
  · exact invFrom_spec inv2 c h1 h2 k
  · exact invFrom_spec inv3 c h1 h2 k
  · exact invFrom_spec inv4 c h1 h2 k
  · exact invFrom_spec inv5 c h1 h2 k
  · exact invFrom_spec inv6 c h1 h2 k
  · exact invFrom_spec inv7 c h1 h2 k
  · exact invFrom_spec inv8 c h1 h2 k
  · exact invFrom_spec inv9 c h1 h2 k
  · exact invFrom_spec inv10 c h1 h2 k
  · exact invFrom_spec inv11 c h1 h2 k
  · exact invFrom_spec inv12 c h1 h2 k
  · exact invFrom_spec inv13 c h1 h2 k
  · exact invFrom_spec inv14 c h1 h2 k
  · exact invFrom_spec inv15 c h1 h2 k
  · exact invFrom_spec inv16 c h1 h2 k
  · exact invFrom_spec inv17 c h1 h2 k
  · exact invFrom_spec inv18 c h1 h2 k
  · exact invFrom_spec inv19 c h1 h2 k
  · exact invFrom_spec inv20 c h1 h2 k
  · exact invFrom_spec inv21 c h1 h2 k
  · exact invFrom_spec inv22 c h1 h2 k
  · exact invFrom_spec inv23 c h1 h2 k
  · exact invFrom_spec inv24 c h1 h2 k
  · exact invFrom_spec inv25 c h1 h2 k
  · exact invFrom_spec inv26 c h1 h2 k
  · exact invFrom_spec inv27 c h1 h2 k
  · exact invFrom_spec inv28 c h1 h2 k
  · exact invFrom_spec inv29 c h1 h2 k
  · exact invFrom_spec inv30 c h1 h2 k
  · exact invFrom_spec inv31 c h1 h2 k

end N113.Main
