import N46.Tables

/-! The checker, in a form the kernel can run: only `Nat` operations that it does with big integers, and structural recursion. -/

namespace N46

/-- Evaluate `n` before it is used (the kernel would otherwise copy the unevaluated term). -/
def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (Nat.succ k)

def Tree.get : Tree → Nat → Nat
  | .leaf v, _ => v
  | .node a b, i => bif Nat.beq (Nat.land i 1) 0 then a.get (Nat.shiftRight i 1) else b.get (Nat.shiftRight i 1)

/-- Bit `i` of `a` moved to place `15 i`, for `i < n`. -/
def spread (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a n) 1) (Nat.mul 15 n)) (spread a n)

def pick (s g : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.mul s g) 405) 32767
def label (c : Nat) : Nat := Nat.land (Nat.shiftRight labTab (Nat.mul 8 c)) 255
def vecAt (t l : Nat) : Nat := Nat.land (Nat.shiftRight t (Nat.mul 3072 l)) (Nat.sub (Nat.pow 2 3072) 1)

def quad (x0 x1 x2 x3 x4 x5 : Nat) : Nat :=
  force (Nat.add x0 x5) fun y0 => force (Nat.add x1 x4) fun y1 => force (Nat.add x2 x3) fun y2 =>
    Nat.add (Nat.add (Nat.add (Nat.mul y0 y0) (Nat.mul y1 y1)) (Nat.mul y2 y2))
      (Nat.add (Nat.mul 1558 (Nat.add (Nat.add (Nat.mul x0 x5) (Nat.mul x1 x4)) (Nat.mul x2 x3)))
        (Nat.mul 40 (Nat.add (Nat.mul y0 y1) (Nat.mul (Nat.add y0 y1) y2))))

def rootSum (s : Nat) (r : Rec) : Nat :=
  force (pick s r.g0) fun c0 =>
  force (vecs.get (Nat.land c0 63)) fun t =>
  force (vecAt t (label c0)) fun x0 =>
  force (vecAt t (label (pick s r.g1))) fun x1 =>
  force (vecAt t (label (pick s r.g2))) fun x2 =>
  force (vecAt t (label (pick s r.g3))) fun x3 =>
  force (vecAt t (label (pick s r.g4))) fun x4 =>
  force (vecAt t (label (pick s r.g5))) fun x5 => quad x0 x1 x2 x3 x4 x5

def total (s : Nat) : List Rec → Nat → Nat
  | [], acc => acc
  | r :: rs, acc => force (Nat.add acc (rootSum s r)) fun acc => total s rs acc

/-- The digit number 47 of the total is negative, by a margin that covers all lower digits. -/
def negAt (b m z : Nat) : Bool :=
  Nat.blt (Nat.shiftLeft (Nat.pow 2 61) m) (Nat.land (Nat.add z (Nat.shiftLeft 1 m)) (Nat.sub (Nat.pow 2 b) 1))

def negative (z : Nat) : Bool := negAt 3072 3008 z

def win (i : Nat) : Nat := Nat.land (Nat.shiftRight winTab (Nat.mul 28 i)) 268435455
def check (a : Nat) : Bool := force (spread a 28) fun s => negative (total s sched 0)

/-- Windows `start, .., start + n - 1`. -/
def checkFrom (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (win (Nat.add start n)) (fun a => check a) && checkFrom start n

end N46
