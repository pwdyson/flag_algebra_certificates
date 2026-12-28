#!/usr/bin/env python3
"""ninecov.py OUT.lean -- writes N113/NineCov.lean: the last step of the coverage proof, from the classes on 8 vertices to the windows on 9 (orders with 4-bit digits)."""
import sys
T = lambda i, j: i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
P = sorted((T(i, j), i, j) for i in range(1, 9) for j in range(i))
hi4 = sum(4 * i << 8 * k for k, i, j in P); lo4 = sum(4 * j << 8 * k for k, i, j in P); tt = sum(T(x, y) << 8 * (16 * x + y) for x in range(9) for y in range(9) if x != y)
src = open('N113/Coverage.lean').read()
def part(a, b): i = src.index(a); return src[i:src.index(b, i)]
def sub(t, *rs):
    for x, y in rs: assert x in t, x; t = t.replace(x, y)
    return t
rowsum = sub(part('theorem rowSum_eq', 'theorem bad_of_okReg'), ('rowSum_eq', 'rowSum9_eq'), ('rowSum', 'rowSum9'), ('hi : i < 8', 'hi : i < 9'), ('hn : n ≤ 8', 'hn : n ≤ 9'), ('tri_tab', 'tri_tab9')).replace('rowSum99', 'rowSum9')
regall = part('theorem regAll_spec', 'theorem rowSum_eq').replace('regAll', 'regAll9').replace('rowSum', 'rowSum9')
bad = part('theorem bad_of_okReg', '/-- Some order of the vertices').replace('bad_of_okReg', 'bad_of_okReg9').replace('okReg allow', 'okReg9 allow').replace('rw [okReg,', 'rw [okReg9,').replace('hN : N ≤ 8', 'hN : N ≤ 9').replace('regAll_spec', 'regAll9_spec').replace('rowSum', 'rowSum9')
compl = part('theorem holds_compl', 'theorem okHint_spec').replace('holds_compl', 'holds_compl9').replace('hN : N ≤ 8', 'hN : N ≤ 9').replace('tri_lt', 'tri_lt9')
hint = part('theorem okHint_spec', 'theorem okExt_spec').replace('okHint', 'okHint9').replace('Entry G', 'Entry9 G').replace('hN : N ≤ 8', 'hN : N ≤ 9').replace('N46.order_of_orBits', 'order_of_orBits9').replace('relabel_lt', 'relabel9_lt').replace('relabel c', 'relabel9 c').replace('N46.nbit_relabel_tri', 'nbit_relabel9_tri').replace('tri_lt', 'tri_lt9').replace('Fin 8', 'Fin 9').replace('okEntry', 'okEntry9').replace('bad_of_okReg', 'bad_of_okReg9').replace('holds_compl', 'holds_compl9').replace('32752', '65520').replace('Nat.shiftRight h 16', 'Nat.shiftRight h 17').replace('Nat.land h 32767', 'Nat.land h 65535').replace('Nat.shiftRight h 15', 'Nat.shiftRight h 16')
hint = sub(hint, ("(by rw [← hσ, ← hσ]; exact fun h => ne' (Fin.ext h))", "(by have := hσ x; have := (σ x).isLt; dsimp only; omega) (by have := hσ y; have := (σ y).isLt; dsimp only; omega)\n      (by have := hσ x; have := hσ y; have : (σ x).val ≠ (σ y).val := fun h => ne' (Fin.ext h); dsimp only; omega)"))
ext = part('theorem okExt_spec', 'def Settled').replace('okExt', 'okExt9').replace('okHint', 'okHint9')
settled = part('def Settled', '/-- One more vertex').replace('Settled', 'Settled9').replace('okHint', 'okHint9').replace('okClasses', 'okClasses9').replace('okExt_spec', 'okExt9_spec')
core = part('/-- One more vertex', 'theorem Cov.step').replace('step_core', 'step_core9').replace('n + 1 ≤ 8', 'n + 1 ≤ 9').replace('Settled', 'Settled9').replace('Entry G T cnt', 'Entry9 G T cnt').replace('Entry Gᶜ T cnt', 'Entry9 Gᶜ T cnt').replace("Entry G' T cnt", "Entry9 G' T cnt").replace('okHint_spec', 'okHint9_spec').replace('tri_lt', 'tri_lt9').replace('Fin 8', 'Fin 9')
step = part('theorem Cov.step', 'theorem Cov.one').replace('Cov.step', 'step9').replace('n + 1 ≤ 8', 'n + 1 ≤ 9').replace('Settled', 'Settled9').replace(': Cov allow sym G (n + 1) T cnt', ': Cov9 allow sym G (n + 1) T cnt').replace('step_core', 'step_core9')
open(sys.argv[1], 'w').write(f'''import N113.Coverage

/-!
# Coverage: from the classes on eight vertices to the windows on nine

As `CovEval.lean` and `Coverage.lean`, with orders of 4-bit digits, table entries of 36 bits and hints `idx + flip * 2^16 + p * 2^17` of 56 bits
(`idx >= 65520`: the first `idx - 65520` vertices of the order `p` induce a regular graph that counts). Written by `gen/ninecov.py`.
-/

namespace N113.Nine

open Finset RegularCert
open N46 (HoldsN nbit nbit_eq nbit_le tri pairs byteAt force force_eq land_shift_one entryAt tri_comm digits_lt digit_eq)

/-- 8-bit entries: `4 i` and `4 j` for the pair number `tri i j`; and `tri x y` at place `16 x + y`. -/
def hi4 : Nat := 0x{hi4:x}
def lo4 : Nat := 0x{lo4:x}
def triTab9 : Nat := 0x{tt:x}

/-- Digit of an order. -/
def od (p s : Nat) : Nat := Nat.land (Nat.shiftRight p s) 15
def entry9 (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 36 i)) 68719476735

def pairBit9 (a p k : Nat) : Nat :=
  Nat.land (Nat.shiftRight a (byteAt triTab9 (Nat.add (Nat.mul 16 (od p (byteAt hi4 k))) (od p (byteAt lo4 k))))) 1

def relabel9 (a p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (pairBit9 a p n) n) (relabel9 a p n)

def orBits9 (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.lor (Nat.shiftLeft 1 (od p (Nat.mul 4 n))) (orBits9 p n)

/-- The number of neighbours of `i` among `0, .., n - 1`, without `i`. -/
def rowSum9 (c i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => Nat.add (bif Nat.beq i j then 0 else Nat.land (Nat.shiftRight c (byteAt triTab9 (Nat.add (Nat.mul 16 i) j))) 1) (rowSum9 c i j)

def regAll9 (c m d : Nat) : Nat → Bool
  | 0 => true
  | i+1 => Nat.beq (rowSum9 c i m) d && regAll9 c m d i

def okReg9 (allow : Nat → Nat → Bool) (N r m : Nat) : Bool :=
  Nat.ble m N && force (rowSum9 r 0 m) fun d => allow m d && regAll9 r m d m

def okEntry9 (sym : Bool) (T cnt N r i flip : Nat) : Bool :=
  Nat.blt i cnt && (bif Nat.beq flip 0 then Nat.beq r (entry9 T i) else
    sym && (Nat.blt (entry9 T i) (Nat.pow 2 (pairs N)) && Nat.beq (Nat.add r (entry9 T i)) (Nat.sub (Nat.pow 2 (pairs N)) 1)))

def okHint9 (allow : Nat → Nat → Bool) (sym : Bool) (T cnt N c h : Nat) : Bool :=
  force (Nat.land h 65535) fun i => force (Nat.shiftRight h 17) fun p => Nat.beq (orBits9 p N) (Nat.sub (Nat.pow 2 N) 1) &&
    force (relabel9 c p (pairs N)) fun r =>
      bif Nat.ble 65520 i then okReg9 allow N r (Nat.sub i 65520) else okEntry9 sym T cnt N r i (Nat.land (Nat.shiftRight h 16) 1)

/-- The extensions of `a` (`n` vertices) by the masks below `m`. -/
def okExt9 (allow : Nat → Nat → Bool) (sym : Bool) (T cnt n a H : Nat) : Nat → Bool
  | 0 => true
  | m+1 => force (Nat.add a (Nat.shiftLeft m (pairs n))) (fun c =>
      okHint9 allow sym T cnt (Nat.succ n) c (Nat.land (Nat.shiftRight H (Nat.mul 56 m)) 72057594037927935)) && okExt9 allow sym T cnt n a H m

def okClasses9 (allow : Nat → Nat → Bool) (sym : Bool) (T0 T cnt n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | s, H :: l => force (entryAt T0 s) (fun a => okExt9 allow sym T cnt n a H (Nat.pow 2 n)) && okClasses9 allow sym T0 T cnt n (Nat.succ s) l

variable {{V : Type*}} {{allow : ℕ → ℕ → Bool}} {{sym : Bool}}

/-! ## Relabelling -/

theorem tri_tab9 : ∀ x y : Fin 9, x ≠ y → byteAt triTab9 (16 * x + y) = tri x y := by decide +kernel

def hiN (k : ℕ) : ℕ := byteAt hi4 k / 4
def loN (k : ℕ) : ℕ := byteAt lo4 k / 4

theorem hiN_loN : ∀ k < 36, byteAt hi4 k = 4 * hiN k ∧ byteAt lo4 k = 4 * loN k := by decide +kernel
theorem pair_of_tri9 : ∀ x y : Fin 9, x ≠ y → tri x y < 36 ∧
    ((hiN (tri x y) = x ∧ loN (tri x y) = y) ∨ (hiN (tri x y) = y ∧ loN (tri x y) = x)) := by decide +kernel
theorem tri_lt9 : ∀ N : Fin 10, ∀ x y : Fin 9, x.val < N.val → y.val < N.val → x ≠ y → tri x y < pairs N := by decide +kernel

theorem relabel9_sum (a p n : ℕ) : relabel9 a p n = ∑ k ∈ range n, pairBit9 a p k * 2 ^ k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [relabel9, ih, sum_range_succ, add_comm (∑ _ ∈ _, _)]
    exact congrArg (· + _) (Nat.shiftLeft_eq _ _)

theorem pairBit9_eq (a p k : ℕ) : pairBit9 a p k = nbit a (byteAt triTab9 (16 * od p (byteAt hi4 k) + od p (byteAt lo4 k))) := land_shift_one _ _

theorem pairBit9_lt (a p k : ℕ) : pairBit9 a p k < 2 := by rw [pairBit9_eq]; exact Nat.lt_succ_of_le (nbit_le _ _)

theorem relabel9_lt (a p n : ℕ) : relabel9 a p n < 2 ^ n := by rw [relabel9_sum]; exact digits_lt _ (pairBit9_lt a p) n

theorem nbit_relabel9 (a p : ℕ) {{n k : ℕ}} (h : k < n) : nbit (relabel9 a p n) k = pairBit9 a p k := by
  rw [nbit_eq, relabel9_sum]; exact digit_eq _ (pairBit9_lt a p) h

theorem nbit_relabel9_tri (a p : ℕ) {{n : ℕ}} {{x y : Fin 9}} (h : x ≠ y) (hn : tri x y < n) (hx : od p (4 * x) < 9) (hy : od p (4 * y) < 9)
    (hd : od p (4 * x) ≠ od p (4 * y)) : nbit (relabel9 a p n) (tri x y) = nbit a (tri (od p (4 * x)) (od p (4 * y))) := by
  obtain ⟨lt, c⟩ := pair_of_tri9 x y h
  obtain ⟨h1, h2⟩ := hiN_loN _ lt
  have tt : ∀ i j : ℕ, i < 9 → j < 9 → i ≠ j → byteAt triTab9 (16 * i + j) = tri i j := fun i j hi hj hij =>
    tri_tab9 ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hij)
  rw [nbit_relabel9 a p hn, pairBit9_eq, h1, h2]
  rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c1, c2]
  · rw [tt _ _ hx hy hd]
  · rw [tt _ _ hy hx hd.symm, tri_comm]

theorem testBit_orBits9 (p n i : ℕ) : (orBits9 p n).testBit i = true ↔ ∃ k < n, od p (4 * k) = i := by
  induction n with
  | zero => simp [orBits9]
  | succ n ih =>
    have e : orBits9 p (n + 1) = 1 <<< od p (4 * n) ||| orBits9 p n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact .inr ⟨k, hk, h⟩
      · exact .inl h

/-- The digits of `p` are an order of `0, .., N - 1`. -/
theorem order_of_orBits9 {{p N : ℕ}} (h : orBits9 p N = 2 ^ N - 1) :
    ∃ σ : Fin N → Fin N, Function.Injective σ ∧ ∀ i, (σ i).val = od p (4 * i) := by
  have lt : ∀ i : Fin N, od p (4 * i) < N := fun i => by
    have := (testBit_orBits9 p N (od p (4 * i))).2 ⟨i, i.2, rfl⟩
    rw [h, Nat.testBit_two_pow_sub_one] at this
    simpa using this
  refine ⟨fun i => ⟨_, lt i⟩, Finite.injective_iff_surjective.2 fun j => ?_, fun i => rfl⟩
  obtain ⟨k, hk, e⟩ := (testBit_orBits9 p N j).1 (by rw [h, Nat.testBit_two_pow_sub_one]; simp)
  exact ⟨⟨k, hk⟩, Fin.ext e⟩

/-! ## The step -/

{regall}{rowsum}{bad}/-- Some order of the vertices of `e` is entry `i` of `T` (36 bits each). -/
def Entry9 (G : SimpleGraph V) (T cnt : ℕ) {{n : ℕ}} (e : Fin n → V) : Prop :=
  ∃ i < cnt, ∃ e' : Fin n → V, Function.Injective e' ∧ (∀ v, (∃ x, e' x = v) ↔ ∃ x, e x = v) ∧
    entry9 T i < 2 ^ pairs n ∧ HoldsN G e' (entry9 T i)

def Cov9 (allow : ℕ → ℕ → Bool) (sym : Bool) (G : SimpleGraph V) (n T cnt : ℕ) : Prop :=
  ∀ e : Fin n → V, Function.Injective e → Bad allow G ∨ Entry9 G T cnt e ∨ (sym = true ∧ Entry9 Gᶜ T cnt e)

{compl}{hint}{ext}{settled}{core}{step}end N113.Nine
''')
