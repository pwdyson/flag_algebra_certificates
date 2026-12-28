import N46.Eval
import N46.CovTables

/-! The checker for the list of windows: every extension of a class by one vertex has a regular six or is in the next table. -/

namespace N46

def byteAt (t i : Nat) : Nat := Nat.land (Nat.shiftRight t (Nat.mul 8 i)) 255
/-- Digit `i` of an order. -/
def dg (p s : Nat) : Nat := Nat.land (Nat.shiftRight p s) 7
def entryAt (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 28 i)) 268435455

/-- The bit of `a` for the pair that `p` puts in place `k`. -/
def pairBit (a p k : Nat) : Nat :=
  Nat.land (Nat.shiftRight a (byteAt triTab (Nat.add (Nat.mul 8 (dg p (byteAt hi3 k))) (dg p (byteAt lo3 k))))) 1

/-- The first `n` bits of the code `a` relabelled by `p`. -/
def relabel (a p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (pairBit a p n) n) (relabel a p n)

def orBits (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.lor (Nat.shiftLeft 1 (dg p (Nat.mul 3 n))) (orBits p n)

def pairs (n : Nat) : Nat := Nat.div (Nat.mul n (Nat.sub n 1)) 2

/-- `h` settles the graph `c` on `N` vertices: a regular six, or an entry of `T` (which has `cnt`). -/
def okHint (T cnt N c h : Nat) : Bool :=
  force (Nat.land h 65535) fun i => force (Nat.shiftRight h 16) fun p =>
    Nat.beq (orBits p N) (Nat.sub (Nat.pow 2 N) 1) &&
      match i with
      | 0 => Nat.ble 6 N && Nat.beq (Nat.land (Nat.shiftRight regTab (relabel c p 15)) 1) 1
      | i+1 => Nat.blt i cnt && Nat.beq (relabel c p (pairs N)) (entryAt T i)

/-- The extensions of `a` (`n` vertices) by the masks below `m`. -/
def okExt (T cnt n a H : Nat) : Nat → Bool
  | 0 => true
  | m+1 => force (Nat.add a (Nat.shiftLeft m (pairs n))) (fun c =>
      okHint T cnt (Nat.succ n) c (Nat.land (Nat.shiftRight H (Nat.mul 40 m)) 1099511627775)) && okExt T cnt n a H m

/-- The classes `s, s + 1, ..` of the table `T0` on `n` vertices, one number of hints for each. -/
def okClasses (T0 T cnt n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | s, H :: l => force (entryAt T0 s) (fun a => okExt T cnt n a H (Nat.pow 2 n)) && okClasses T0 T cnt n (Nat.succ s) l

def places (i : Nat) : List Nat :=
  match i with
  | 0 => [0, 1, 3, 6, 10]
  | 1 => [0, 2, 4, 7, 11]
  | 2 => [1, 2, 5, 8, 12]
  | 3 => [3, 4, 5, 9, 13]
  | 4 => [6, 7, 8, 9, 14]
  | _ => [10, 11, 12, 13, 14]

def bitSum (c : Nat) : List Nat → Nat
  | [] => 0
  | k :: l => Nat.add (Nat.land (Nat.shiftRight c k) 1) (bitSum c l)

def degrees (c : Nat) : Nat → Bool
  | 0 => true
  | i+1 => Nat.beq (bitSum c (places i)) (bitSum c (places 0)) && degrees c i

def okReg : Nat → Bool
  | 0 => true
  | c+1 => (match Nat.land (Nat.shiftRight regTab c) 1 with
      | 0 => true
      | _+1 => degrees c 6) && okReg c

end N46
