import N113.EqsTab
import N113.EqsCls
import N113.NineCompl
import N113.WideCov
import N113.Score39

/-! Written by `gen/eqsix39.py`. -/

namespace N113.Eqs

open N46 (force force_eq)

/-- Windows `start, .., start + n - 1`. -/
def checkFrom (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (Wide.entry9 cls9 (Nat.add start n)) (fun a => Nine39.check labels vecs a) && checkFrom start n

theorem checkFrom_spec {s n : ℕ} (h : checkFrom s n = true) : ∀ i, s ≤ i → i < s + n → Nine39.check labels vecs (Wide.entry9 cls9 i) = true := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    rw [checkFrom, force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < Nat.succ (s + n) from h2) with hi | rfl
    · exact ih h.2 i h1 hi
    · exact h.1

theorem below {P : ℕ → Prop} {a b : ℕ} (h : ∀ i < a, P i) (h' : ∀ i, a ≤ i → i < b → P i) : ∀ i < b, P i := fun i hi =>
  if q : i < a then h i q else h' i (by omega) hi

/-- One table serves a graph and its complement. -/
theorem rev : ∀ r < 1024, Nine.revOk labels r = true := fun r h =>
  Nine.revsOk_spec (tr := labels) (s := 0) (n := 1024) (by decide +kernel) r (Nat.zero_le r) (by omega)

end N113.Eqs
