import N113.Packed
import N46.Score

/-!
# Sums of products of packed vectors

`Rep D n T C S`: the number `T` is, modulo `(2^D)^n`, a packed list of `2 n` digits of size at most `C`, and its middle digit (number `n - 1`) is `S`.
Products of two palindromic vectors have the dot product there; sums and multiples follow. `Rep.neg` reads the sign.
-/

namespace N113

open Finset
open N46 (pack conv pack_mul conv_middle abs_conv_le entry_neg negAt)

def Rep (D n : ℕ) (T C S : ℤ) : Prop :=
  ∃ s : ℕ → ℤ, (∀ k, |s k| ≤ C) ∧ T ≡ pack (2 ^ D) (2 * n) s [ZMOD (2 ^ D) ^ n] ∧ s (n - 1) = S

variable {D n : ℕ}

theorem pack_add (B : ℤ) (n : ℕ) (a b : ℕ → ℤ) : pack B n (fun k => a k + b k) = pack B n a + pack B n b := by
  simp only [pack, add_mul, sum_add_distrib]

theorem pack_smul (B : ℤ) (n : ℕ) (c : ℤ) (a : ℕ → ℤ) : pack B n (fun k => c * a k) = c * pack B n a := by
  simp only [pack, mul_sum, mul_assoc]

theorem Rep.zero : Rep D n 0 0 0 := ⟨fun _ => 0, by simp, by simp [pack], rfl⟩

theorem Rep.mul {K x y : ℕ} (hD : 0 < D) (hx : okVec D n K x = true) (hy : okVec D n K y = true) :
    Rep D n ((x : ℤ) * y) (n * (K * K)) (∑ i ∈ range n, entry D n K x i * entry D n K y i) := by
  obtain ⟨bx, -, cx⟩ := entry_spec hD hx
  obtain ⟨by', py, cy⟩ := entry_spec hD hy
  refine ⟨conv n (entry D n K x) (entry D n K y), abs_conv_le bx by', ?_, conv_middle _ _ py⟩
  rw [← pack_mul]
  exact cx.mul cy

theorem Rep.add {T C S T' C' S' : ℤ} (h : Rep D n T C S) (h' : Rep D n T' C' S') : Rep D n (T + T') (C + C') (S + S') := by
  obtain ⟨s, b, c, m⟩ := h
  obtain ⟨s', b', c', m'⟩ := h'
  refine ⟨fun k => s k + s' k, fun k => (abs_add_le _ _).trans (add_le_add (b k) (b' k)), ?_, by dsimp only; rw [m, m']⟩
  rw [pack_add]; exact c.add c'

theorem Rep.smul {T C S : ℤ} (h : Rep D n T C S) {c : ℤ} (hc : 0 ≤ c) : Rep D n (c * T) (c * C) (c * S) := by
  obtain ⟨s, b, e, m⟩ := h
  refine ⟨fun k => c * s k, fun k => by rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (b k) hc, ?_, by dsimp only; rw [m]⟩
  rw [pack_smul]; exact e.mul_left c

theorem Rep.sum {α : Type*} (t : Finset α) {T C S : α → ℤ} (h : ∀ x ∈ t, Rep D n (T x) (C x) (S x)) :
    Rep D n (∑ x ∈ t, T x) (∑ x ∈ t, C x) (∑ x ∈ t, S x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Rep.zero
  | insert x t hx ih =>
    rw [sum_insert hx, sum_insert hx, sum_insert hx]
    exact (h x (mem_insert_self _ _)).add (ih fun y hy => h y (mem_insert_of_mem hy))

theorem Rep.list {α : Type*} {C : ℤ} (l : List α) {T S : α → ℤ} (h : ∀ x ∈ l, Rep D n (T x) C (S x)) :
    Rep D n (l.map T).sum (l.length * C) (l.map S).sum := by
  induction l with
  | nil => simpa using Rep.zero
  | cons x l ih =>
    have := (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rwa [show ((l.length : ℤ) + 1) * C = C + l.length * C by ring]

theorem Rep.neg {z : ℕ} {C S : ℤ} (hD : 62 ≤ D) (hn : 0 < n) (h : Rep D n z C S) (hC : C ≤ 2 ^ 61 - 2)
    (t : negAt (D * n) (D * (n - 1)) z = true) : S < 0 := by
  obtain ⟨s, b, c, rfl⟩ := h
  have key : 2 ^ 61 * 2 ^ (D * (n - 1)) < (z + 2 ^ (D * (n - 1))) % 2 ^ (D * n) := by
    unfold negAt at t
    have t := Nat.le_of_ble_eq_true t
    rw [N46.land_pred] at t
    have e1 : Nat.shiftLeft (Nat.pow 2 61) (D * (n - 1)) = 2 ^ 61 * 2 ^ (D * (n - 1)) := Nat.shiftLeft_eq _ _
    have e2 : Nat.shiftLeft 1 (D * (n - 1)) = 2 ^ (D * (n - 1)) := (Nat.shiftLeft_eq _ _).trans (one_mul _)
    rw [e1, e2] at t
    exact t
  have n1 : n - 1 + 1 = n := by omega
  have big : (2 : ℤ) ^ 61 - 2 + 2 < 2 ^ D := by
    have : (2 : ℤ) ^ 62 ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
    norm_num at this ⊢; omega
  refine entry_neg (B := 2 ^ D) (C := 2 ^ 61 - 2) (z := z) (n := 2 * n) (m := n - 1) big (by omega) (fun i => (b i).trans hC) ?_ ?_
  · rw [n1]; exact c
  · rw [n1, sub_add_cancel, ← pow_mul, ← pow_mul]
    exact_mod_cast key

end N113
