import N113.CapEval
import N113.MainTab
import N113.MainVec

/-!
# The checker for the main certificate

As `N113/CapEval.lean`, with 64 digits of 72 bits, the weights `w0, w1, w2`, and both the graph and its complement. The cap term: for a triangle `S`, a
vertex `v` outside it and the weight `g` of `phi (all but v, S)`: `g (16 - c - (host - 7) [v in P])`, where `P` holds the common non-neighbours of `S`
and `c` counts those other than `v`. A negative term `- m` is added as `m (2^72 - 1)`: the total is read modulo `2^72` at its digit.
-/

namespace N113.Main

open N46 (force byteAt pick Rec sched spread)

def vecAt (t l : Nat) : Nat := Nat.land (Nat.shiftRight t (Nat.mul 4608 l)) (Nat.sub (Nat.pow 2 4608) 1)
def label (c : Nat) : Nat := Nat.land (Nat.shiftRight lab4 (Nat.mul 8 c)) 255

def quad (x0 x1 x2 x3 x4 x5 : Nat) : Nat :=
  force (Nat.add x0 x5) fun y0 => force (Nat.add x1 x4) fun y1 => force (Nat.add x2 x3) fun y2 =>
    Nat.add (Nat.mul w2 (Nat.add (Nat.add (Nat.mul y0 y0) (Nat.mul y1 y1)) (Nat.mul y2 y2)))
      (Nat.add (Nat.mul (Nat.sub (Nat.mul 2 w0) (Nat.mul 2 w2)) (Nat.add (Nat.add (Nat.mul x0 x5) (Nat.mul x1 x4)) (Nat.mul x2 x3)))
        (Nat.mul (Nat.mul 2 w1) (Nat.add (Nat.mul y0 y1) (Nat.mul (Nat.add y0 y1) y2))))

/-- The terms of a root type without vectors are skipped. -/
def sum4 (s : Nat) (r : Rec) : Nat :=
  force (pick s r.g0) fun c0 =>
  force (vec4.get (Nat.land c0 63)) fun t => bif Nat.beq t 0 then 0 else
  force (vecAt t (label c0)) fun x0 =>
  force (vecAt t (label (pick s r.g1))) fun x1 =>
  force (vecAt t (label (pick s r.g2))) fun x2 =>
  force (vecAt t (label (pick s r.g3))) fun x3 =>
  force (vecAt t (label (pick s r.g4))) fun x4 =>
  force (vecAt t (label (pick s r.g5))) fun x5 => quad x0 x1 x2 x3 x4 x5

def all4 (s : Nat) : List Rec → Nat → Nat
  | [], acc => acc
  | r :: rs, acc => force (Nat.add acc (sum4 s r)) fun acc => all4 s rs acc

def sum6 (A x y : Nat) : Nat :=
  force (vec6.get (phi A (Nat.sub 255 (Nat.shiftLeft 1 y)) (Nat.shiftLeft 1 x))) fun u =>
  force (vec6.get (phi A (Nat.sub 255 (Nat.shiftLeft 1 x)) (Nat.shiftLeft 1 y))) fun v =>
    Nat.add (Nat.mul w1 (Nat.add (Nat.mul u u) (Nat.mul v v))) (Nat.mul (Nat.mul 2 w0) (Nat.mul u v))

def all6 (A : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (x, y) :: l, acc => force (Nat.add acc (sum6 A x y)) fun acc => all6 A l acc

/-- The cap terms of the set `S` with the common non-neighbours `P`, for the vertices `v < n` outside `S`. -/
def capV (A S P : Nat) : Nat → Nat
  | 0 => 0
  | v+1 => Nat.add (bif Nat.beq (bit S v) 0 then
      force (Nat.sub 255 (Nat.shiftLeft 1 v)) fun R => Nat.mul (capW.get (phi A R S))
        (bif Nat.beq (bit P v) 0 then Nat.sub 16 (pop (Nat.land P R))
          else Nat.mul (Nat.sub (Nat.add (Nat.sub host 7) (pop (Nat.land P R))) 16) 4722366482869645213695)
      else 0) (capV A S P v)

/-- The cap terms of `{x, y, z}`; 0 if it is not a triangle. -/
def capS (A x y z : Nat) : Nat :=
  bif Nat.beq (Nat.mul (bit (byteAt A x) y) (Nat.mul (bit (byteAt A x) z) (bit (byteAt A y) z))) 0 then 0 else
    force (Nat.add (Nat.shiftLeft 1 x) (Nat.add (Nat.shiftLeft 1 y) (Nat.shiftLeft 1 z))) fun S =>
    force (Nat.sub 255 (Nat.lor S (Nat.lor (byteAt A x) (Nat.lor (byteAt A y) (byteAt A z))))) fun P => capV A S P 8

def capAll (A : Nat) : List (Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (x, y, z) :: l, acc => force (Nat.add acc (capS A x y z)) fun acc => capAll A l acc

def triples : List (Nat × Nat × Nat) := [
  (0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (0, 1, 4), (0, 2, 4), (1, 2, 4), (0, 3, 4), (1, 3, 4), (2, 3, 4),
  (0, 1, 5), (0, 2, 5), (1, 2, 5), (0, 3, 5), (1, 3, 5), (2, 3, 5), (0, 4, 5), (1, 4, 5), (2, 4, 5), (3, 4, 5),
  (0, 1, 6), (0, 2, 6), (1, 2, 6), (0, 3, 6), (1, 3, 6), (2, 3, 6), (0, 4, 6), (1, 4, 6), (2, 4, 6), (3, 4, 6),
  (0, 5, 6), (1, 5, 6), (2, 5, 6), (3, 5, 6), (4, 5, 6), (0, 1, 7), (0, 2, 7), (1, 2, 7), (0, 3, 7), (1, 3, 7),
  (2, 3, 7), (0, 4, 7), (1, 4, 7), (2, 4, 7), (3, 4, 7), (0, 5, 7), (1, 5, 7), (2, 5, 7), (3, 5, 7), (4, 5, 7),
  (0, 6, 7), (1, 6, 7), (2, 6, 7), (3, 6, 7), (4, 6, 7), (5, 6, 7)]

/-- The middle digit, number 63, starts at this bit. -/
def mid : Nat := 4536

/-- One of the two graphs: squares, then caps shifted to the middle digit. -/
def one (a acc : Nat) : Nat :=
  force (spread a 28) fun s => force (all4 s sched acc) fun z => force (adj a 8) fun A => force (all6 A Cap.outside z) fun z =>
    Nat.add z (Nat.shiftLeft (capAll A triples 0) mid)

def total (a : Nat) : Nat := force (one a 0) fun z => one (Nat.sub 268435455 a) z

def negT (b m t z : Nat) : Bool := Nat.blt (Nat.shiftLeft (Nat.pow 2 t) m) (Nat.land (Nat.add z (Nat.shiftLeft 1 m)) (Nat.sub (Nat.pow 2 b) 1))

/-- The middle digit of the total is negative, by a margin that covers all lower digits. -/
def negative (z : Nat) : Bool := negT 4608 mid 70 z

def check (a : Nat) : Bool := force (total a) negative

/-- Windows `start, .., start + n - 1`. -/
def checkFrom (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => force (N46.entryAt cls8 (Nat.add start n)) (fun a => check a) && checkFrom start n

end N113.Main
