#!/usr/bin/env python3
"""nineinv.py OUT.lean -- writes N113/NineInv.lean: a table of 1,024 rows of 2,048 labels (16 bits each) is invariant under the five moves of NineFlag; whole rows at a time."""
import sys
def swap(i, j):     # exchange the bits i < j of the place t of a label
    A = B = 0
    for t in range(2048):
        a, b = t >> i & 1, t >> j & 1
        if a == b: A |= 65535 << 16 * t
        elif a: B |= 65535 << 16 * t
    return A, B, (1 << j) - (1 << i)
sw = [(k, k + 1) for k in range(4)] + [(k + 5, k + 6) for k in range(4)] + [(i, i + 5) for i in range(5)]
defs, okth = [], []
for n, (i, j) in enumerate(sw):
    A, B, s = swap(i, j); defs += [f'def A{n} : Nat := 0x{A:x}', f'def B{n} : Nat := 0x{B:x}', f'/-- Exchange of the bits {i} and {j} of the place. -/', f'def sw{n} (T : Nat) : Nat := swp A{n} B{n} {s} T',
        f'def pl{n} (t : Nat) : Nat := place {i} {j} {s} t']
    okth.append(f'theorem ok{n} : okAll A{n} B{n} {s} pl{n} 2048 = true := by decide +kernel')
rows = [[k, 4 + k] for k in range(4)] + [[8, 9, 10, 11, 12]]
comp = lambda f, l, x: x if not l else f'({f}{l[-1]} {comp(f, l[:-1], x)})'
rm = '\n'.join(f'def rowMv{k} (T : Nat) : Nat := {comp("sw", l, "T")}' for k, l in enumerate(rows))
# dg (sw_last (.. (sw_first T))) t = dg T (pl_first (.. (pl_last t)))
tm = '\n'.join(f'def tail{k} (t : Nat) : Nat := {comp("pl", l[::-1], "t")}' for k, l in enumerate(rows))
spec = ''
for k, l in enumerate(rows):
    x = 't'; st = []
    for n in l[::-1]: st.append((n, x)); x = f'(pl{n} {x})'
    spec += f'theorem rowMv{k}_spec (T : ℕ) {{t : ℕ}} (h : t < 2048) : dg (rowMv{k} T) t = dg T (tail{k} t) := by\n'
    prev = 'h'
    for m, (n, y) in enumerate(st): spec += f'  have h{m} := (okAll_spec ok{n} {y} {prev}).1\n'; prev = f'h{m}'
    spec += f'  unfold rowMv{k} tail{k}\n'; prev = 'h'
    for m, (n, y) in enumerate(st): spec += f'  rw [show sw{n} = swp A{n} B{n} _ from rfl, swp_spec ok{n} _ {prev}]\n'; prev = f'h{m}'
    spec += '\n'
open(sys.argv[1], 'w').write('''import N113.NineFlag

/-!
# The label table does not depend on the order of the vertices of a flag

The label of a code `c` is entry `c / 1024` (tail bits) of row `c % 1024` (root bits). A move exchanges bits of the place of an entry; `swp` does such an
exchange for the 2,048 entries of a row at once, by two masks and two shifts. Written by `gen/nineinv.py`.
-/

namespace N113.Nine

open N46 (force force_eq)

set_option maxRecDepth 100000

/-- Entry `t` of a row. -/
def dg (T t : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 16 t)) 65535

theorem dg_bit (T t j : ℕ) : (dg T t).testBit j = (T.testBit (16 * t + j) && decide (j < 16)) := by
  change ((T >>> (16 * t)) &&& (2 ^ 16 - 1)).testBit j = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_comm]

def swp (A B s T : Nat) : Nat :=
  Nat.lor (Nat.land T A) (Nat.lor (Nat.shiftLeft (Nat.land T B) (Nat.mul 16 s)) (Nat.land (Nat.shiftRight T (Nat.mul 16 s)) B))

theorem dg_and (a b t : ℕ) : dg (a &&& b) t = dg a t &&& dg b t :=
  Nat.eq_of_testBit_eq fun j => by
    simp only [dg_bit, Nat.testBit_and]
    cases a.testBit (16 * t + j) <;> cases b.testBit (16 * t + j) <;> simp

theorem dg_or (a b t : ℕ) : dg (a ||| b) t = dg a t ||| dg b t :=
  Nat.eq_of_testBit_eq fun j => by
    simp only [dg_bit, Nat.testBit_or]
    cases a.testBit (16 * t + j) <;> cases b.testBit (16 * t + j) <;> simp

theorem dg_shr (a s t : ℕ) : dg (a >>> (16 * s)) t = dg a (t + s) :=
  Nat.eq_of_testBit_eq fun j => by
    simp only [dg_bit, Nat.testBit_shiftRight]
    rw [show 16 * s + (16 * t + j) = 16 * (t + s) + j by ring]

theorem dg_shl (a s t : ℕ) : dg (a <<< (16 * s)) t = if s ≤ t then dg a (t - s) else 0 :=
  Nat.eq_of_testBit_eq fun j => by
    split_ifs with h
    · simp only [dg_bit, Nat.testBit_shiftLeft]
      rw [show 16 * t + j - 16 * s = 16 * (t - s) + j by omega, decide_eq_true (show 16 * t + j ≥ 16 * s by omega), Bool.true_and]
    · simp only [dg_bit, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hj : j < 16
      · rw [decide_eq_false (show ¬ 16 * t + j ≥ 16 * s by omega)]; simp
      · simp [hj]

theorem dg_full (T t : ℕ) : dg T t &&& 65535 = dg T t :=
  Nat.eq_of_testBit_eq fun j => by
    change (dg T t &&& (2 ^ 16 - 1)).testBit j = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, dg_bit]
    cases T.testBit (16 * t + j) <;> simp

theorem dg_swp (A B s T t : ℕ) : dg (swp A B s T) t =
    (dg T t &&& dg A t) ||| ((if s ≤ t then dg T (t - s) &&& dg B (t - s) else 0) ||| (dg T (t + s) &&& dg B t)) := by
  change dg ((T &&& A) ||| (((T &&& B) <<< (16 * s)) ||| ((T >>> (16 * s)) &&& B))) t = _
  rw [dg_or, dg_or, dg_and, dg_shl, dg_and, dg_and, dg_shr]

/-- The place `t` with its bits `i` and `j` exchanged; `s = 2^j - 2^i`. -/
def place (i j s t : Nat) : Nat :=
  bif Nat.beq (Nat.land (Nat.shiftRight t i) 1) (Nat.land (Nat.shiftRight t j) 1) then t
  else bif Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1 then Nat.add t s else Nat.sub t s

/-- The masks do at entry `t` what `p t` says. -/
def okAt (A B s : Nat) (p : Nat → Nat) (t : Nat) : Bool :=
  force (dg A t) fun a => force (dg B t) fun b => force (bif Nat.ble s t then dg B (Nat.sub t s) else 0) fun d => Nat.blt (p t) 2048 &&
    ((Nat.beq a 65535 && Nat.beq b 0 && Nat.beq d 0 && Nat.beq (p t) t) ||
     (Nat.beq a 0 && Nat.beq b 65535 && Nat.beq d 0 && Nat.beq (p t) (Nat.add t s)) ||
     (Nat.beq a 0 && Nat.beq b 0 && Nat.beq d 65535 && Nat.beq (p t) (Nat.sub t s) && Nat.ble s t))

def okAll (A B s : Nat) (p : Nat → Nat) : Nat → Bool
  | 0 => true
  | n+1 => okAt A B s p n && okAll A B s p n

theorem okAt_spec {A B s : ℕ} {p : ℕ → ℕ} {t : ℕ} (h : okAt A B s p t = true) :
    p t < 2048 ∧ ∀ T, dg (swp A B s T) t = dg T (p t) := by
  simp only [okAt, force_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Nat.add_eq, Nat.sub_eq] at h
  obtain ⟨lt, h⟩ := h
  refine ⟨lt, fun T => ?_⟩
  rw [dg_swp]
  have d0 : (bif Nat.ble s t then dg B (t - s) else 0) = 0 → (if s ≤ t then dg T (t - s) &&& dg B (t - s) else 0) = 0 := fun e => by
    split_ifs with le
    · rw [Nat.ble_eq_true_of_le le, cond_true] at e; rw [e, Nat.and_zero]
    · rfl
  rcases h with (⟨⟨⟨a, b⟩, d⟩, e⟩ | ⟨⟨⟨a, b⟩, d⟩, e⟩) | ⟨⟨⟨⟨a, b⟩, d⟩, e⟩, le⟩
  · rw [d0 d, a, b, e, dg_full, Nat.and_zero, Nat.or_zero, Nat.or_zero]
  · rw [d0 d, a, b, e, dg_full, Nat.and_zero, Nat.zero_or, Nat.zero_or]
  · rw [Nat.ble_eq_true_of_le le, cond_true] at d
    rw [if_pos le, d, a, b, e, dg_full, Nat.and_zero, Nat.and_zero, Nat.or_zero, Nat.zero_or]

theorem okAll_spec {A B s : ℕ} {p : ℕ → ℕ} {n : ℕ} (h : okAll A B s p n = true) :
    ∀ t < n, p t < 2048 ∧ ∀ T, dg (swp A B s T) t = dg T (p t) := by
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    rw [okAll, Bool.and_eq_true] at h
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
    · exact ih h.2 t ht
    · exact okAt_spec h.1

theorem swp_spec {A B s : ℕ} {p : ℕ → ℕ} (h : okAll A B s p 2048 = true) (T : ℕ) {t : ℕ} (ht : t < 2048) :
    dg (swp A B s T) t = dg T (p t) := (okAll_spec h t ht).2 T

''' + '\n'.join(defs) + '\n\n' + '\n'.join(okth) + '\n\n' + rm + '\n\n' + tm + '\n\n' + spec + 'end N113.Nine\n')
