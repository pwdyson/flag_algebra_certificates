/-
Constants for 19 vertices, the table of patterns, and the command `glue_case` that loads one refuted case and gives it to the kernel.
-/
import Lean
import GlueSat
namespace Rup

def W19 : Nat := nat_lit 343
def K19 : Nat := nat_lit 342
def q19 : Nat := nat_lit 18

/-- Degrees of vertex `v` in the pattern `p` on `m` vertices. -/
def pdeg (p m v : Nat) : Nat := (List.range m).foldl (fun s u => s + if u < v then pbit p u v else if v < u then pbit p v u else 0) 0

def isReg (p m : Nat) : Bool := (List.range m).all fun v => pdeg p m v == pdeg p m 0

/-- The 15 pairs in g6 order put at their places `8 b + a`. -/
def place (x : Nat) : Nat := (((List.range 6).flatMap fun b => (List.range b).map fun a => (a, b)).foldl (fun (s : Nat × Nat) ab => (s.1 ||| ((x >>> s.2 &&& 1) <<< (8 * ab.2 + ab.1)), s.2 + 1)) (0, 0)).1

open Lean Elab Command

/-- Adds the definition `n : Nat := v`, the number given directly to the kernel. -/
def addNat (n : Name) (v : Nat) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit v, hints := .abbrev, safety := .safe })

run_cmd liftCoreM do
  let rep (W : Nat) := (List.range 128).foldl (fun s k => s + 1 <<< (W * k)) 0
  addNat `Rup.R19 (rep 343); addNat `Rup.Rq19 (rep 18); addNat `Rup.M19 (2 ^ 342 - 1); addNat `Rup.Q19 (2 ^ 18 - 1)
  addNat `Rup.E19 (rep 343 * (List.range 171).foldl (fun s k => s + 1 <<< (2 * k)) 0)
  let regs := (List.range (2 ^ 15)).filterMap fun x => let p := place x; if isReg p 6 then some p else none
  let tab := regs ++ [(((List.range 4).flatMap fun b => (List.range b).map fun a => 8 * b + a).foldl (fun s i => s + 1 <<< i) 0), 0]
  unless regs.length = 172 do throwError "patterns"
  addNat `Rup.Pt ((tab.zipIdx).foldl (fun s x => s + x.1 <<< (64 * x.2)) 0)

set_option exponentiation.threshold 50000
/-- `E19` is 1 exactly at the even places of its slots, below the last one. -/
theorem hE19 : ∀ k j, j < 343 → E19.testBit (343 * k + j) = true → j % 2 = 0 ∧ j + 1 < 343 := by
  have h : ∀ k < 128, (List.range 343).all (fun j => !((E19 >>> (343 * k)).testBit j) || (j % 2 == 0 && Nat.blt (j + 1) 343)) = true := by decide +kernel
  have h0 : E19 < 2 ^ (343 * 128) := by decide +kernel
  intro k j hj hb
  by_cases hk : k < 128
  · have h1 := List.all_eq_true.mp (h k hk) j (List.mem_range.mpr hj)
    rw [Nat.testBit_shiftRight, hb] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1, Nat.le_of_ble_eq_true h1.2⟩
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by omega) (by have := Nat.mul_le_mul_left 343 (Nat.le_of_not_lt hk); omega)))] at hb
    cases hb

theorem good19 : Good W19 K19 M19 R19 E19 q19 Q19 Rq19 where
  hW := rfl
  hM := by decide +kernel
  hR := by decide +kernel
  hE := hE19
  hq := by decide +kernel
  hQ := by decide +kernel
  hRq := by decide +kernel

/-- `Refuted` for 19 vertices, no regular set of six, no four mutually adjacent, no five independent, fewer than `d` neighbours. -/
abbrev Ref19 (d : Nat) (es ns : List Nat) : Prop := Refuted Pt 19 d es ns
abbrev Step19 (d D X i e : Nat) : Prop := Step W19 M19 D Pt 19 d X i e
noncomputable abbrev Sets19 (D m lo hi e : Nat) (l : List Nat) (i : Nat) : Bool := sets W19 M19 D Pt (nat_lit 19) m lo hi e l i
noncomputable abbrev Degs19 (d D e : Nat) (l : List Nat) (i : Nat) : Bool := degs W19 M19 D (nat_lit 19) d e l i
noncomputable abbrev All19 (D X e : Nat) (l : List Nat) (i : Nat) : Bool := all W19 M19 R19 E19 q19 Q19 Rq19 D X e l i
noncomputable abbrev Ends19 (D X e : Nat) (es ns : List Nat) : Bool := ends W19 M19 D X e es ns
theorem s6 (d D X i e : Nat) (l : List Nat) (h : Sets19 D (nat_lit 6) (nat_lit 0) (nat_lit 172) e l i = true) : Step19 d D X i e := step6 l h
theorem s4 (d D X i e : Nat) (l : List Nat) (h : Sets19 D (nat_lit 4) (nat_lit 172) (nat_lit 173) e l i = true) : Step19 d D X i e := step4 l h
theorem s5 (d D X i e : Nat) (l : List Nat) (h : Sets19 D (nat_lit 5) (nat_lit 173) (nat_lit 174) e l i = true) : Step19 d D X i e := step5 l h
theorem sd (d D X i e : Nat) (l : List Nat) (h : Degs19 d D e l i = true) : Step19 d D X i e := stepd l h
theorem sl (d D X i e : Nat) (l : List Nat) (hX : Nat.blt X (Nat.shiftLeft 1 K19) = true) (h : All19 D X e l i = true) : Step19 d D X i e := stepl good19 hX l h
theorem st (d D X i j e : Nat) (h1 : Step19 d D X i j) (h2 : Step19 d D X j e) : Step19 d D X i e := h1.trans h2
theorem fin (d D X e : Nat) (es ns : List Nat) (h : Ends19 D X e es ns = true) (s : Step19 d D X (nat_lit 0) e) : Ref19 d es ns := refuted h s

/-- The number in the bytes `i, ..., i+n-1`, little endian. -/
partial def num (b : ByteArray) (i n : Nat) : Nat :=
  if n = 8 then (b.extract i (i + 8)).toUInt64LE!.toNat
  else if n < 8 then Id.run do
    let mut s := 0
    for k in [0:n] do s := s + (b.get! (i + k)).toNat <<< (8 * k)
    return s
  else let h := (n + 7) / 16 * 8; let h := if h = 0 then 8 else h; num b i h + (num b (i + h) (n - h)) <<< (8 * h)

/-- `glue_case name "file" P`: the theorem `name : Ref19 d es ns` for the case in the file (written by mkcase.py); `P` clauses in one kernel check. -/
elab "glue_case " n:ident f:str P:num : command => liftCoreM do
  let b ← IO.FS.readBinFile f.getString
  let P := P.getNat
  let nat := mkConst ``Nat
  let list (a : Array Nat) : Expr := a.foldr (fun x l => mkApp3 (mkConst ``List.cons [0]) nat (mkRawNatLit x) l) (mkApp (mkConst ``List.nil [0]) nat)
  let mut p := 0
  let next (p : Nat) : Nat × Nat := let c := num b p 4; (num b (p + 4) c, p + 4 + c)
  let mut xs : Array Nat := #[]
  for _ in [0:8] do
    let (x, p') := next p
    p := p'; xs := xs.push x
  let mut ls : Array (Array Nat) := #[]
  for _ in [0:7] do
    let (c, p') := next p
    p := p'
    let mut a : Array Nat := #[]
    for _ in [0:c] do
      let (x, p') := next p
      p := p'; a := a.push x
    ls := ls.push a
  unless p = b.size do throwError "bytes left"
  unless xs[0]! = 19 do throwError "not a case on 19 vertices"
  let nm := n.getId
  let t0 ← IO.monoMsNow
  addNat (nm ++ `D) xs[2]!
  let D := mkConst (nm ++ `D)
  let d := mkRawNatLit xs[1]!
  let X := mkRawNatLit (ls[0]!.foldl (fun s x => s + 1 <<< ((x >>> 5) * ((x >>> 5) - 1) + 1 + 2 * (x &&& 31))) 0 + ls[1]!.foldl (fun s x => s + 1 <<< ((x >>> 5) * ((x >>> 5) - 1) + 2 * (x &&& 31))) 0)
  let tt := mkConst ``Bool.true
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) tt
  let mut steps : Array (Expr × Nat × Nat) := #[]
  for (l, k) in (ls.extract 2 7).zipIdx do
    let mut i := if k = 0 then 0 else xs[2 + k]!
    for c in [0:(l.size + P - 1) / P] do
      let r := l.extract (c * P) (c * P + P)
      let e := i + r.size
      let a := (mkRawNatLit i, mkRawNatLit e, list r)
      let args := #[d, D, X, a.1, a.2.1, a.2.2]
      let pf := if k = 4 then mkAppN (mkConst ``sl) (args ++ #[refl, refl]) else mkAppN (mkConst (#[``s6, ``s4, ``s5, ``sd][k]!)) (args.push refl)
      -- the check itself: `refl` against the evaluated test
      let t := nm ++ .num (.num `t k) c
      addDecl (.thmDecl { name := t, levelParams := [], type := mkAppN (mkConst ``Step19) #[d, D, X, a.1, a.2.1], value := pf })
      steps := steps.push (mkConst t, i, e); i := e
  let some (s0, _, e0) := steps[0]? | throwError "no clauses"
  let mut s := s0
  let mut e := e0
  for (s', _, e') in steps.extract 1 steps.size do
    s := mkAppN (mkConst ``st) #[d, D, X, mkRawNatLit 0, mkRawNatLit e, mkRawNatLit e', s, s']; e := e'
  unless e = xs[7]! do throwError "number of clauses"
  let es := list ls[0]!
  let ns := list ls[1]!
  addDecl (.thmDecl { name := nm, levelParams := [], type := mkAppN (mkConst ``Ref19) #[d, es, ns], value := mkAppN (mkConst ``fin) #[d, D, X, mkRawNatLit e, es, ns, refl, s] })
  IO.println s!"{nm}: {steps.size} pieces, kernel {(← IO.monoMsNow) - t0} ms"

end Rup
#print axioms Rup.good19
