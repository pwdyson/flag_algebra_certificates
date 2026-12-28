import N46.CovEval

/-!
# The checker for the two lists of windows

As `N46/CovEval.lean`, with two changes: which regular subgraphs count is a parameter `allow m d` (`m` vertices, degree `d`), and with `sym` a graph may
also be settled by its complement. A hint is `idx + flip * 2^15 + p * 2^16`, `p` an order of the vertices; `idx >= 32752`: the first `idx - 32752` vertices of
that order induce a regular graph that counts; otherwise the graph (or with `flip` its complement) is entry `idx` of the table in that order.
-/

namespace N113

open N46 (force byteAt entryAt relabel orBits pairs triTab)

/-- The number of neighbours of `i` among `0, .., n - 1`, without `i`. -/
def rowSum (c i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => Nat.add (bif Nat.beq i j then 0 else Nat.land (Nat.shiftRight c (byteAt triTab (Nat.add (Nat.mul 8 i) j))) 1) (rowSum c i j)

def regAll (c m d : Nat) : Nat → Bool
  | 0 => true
  | i+1 => Nat.beq (rowSum c i m) d && regAll c m d i

def okReg (allow : Nat → Nat → Bool) (N r m : Nat) : Bool :=
  Nat.ble m N && force (rowSum r 0 m) fun d => allow m d && regAll r m d m

def okEntry (sym : Bool) (T cnt N r i flip : Nat) : Bool :=
  Nat.blt i cnt && (bif Nat.beq flip 0 then Nat.beq r (entryAt T i) else
    sym && (Nat.blt (entryAt T i) (Nat.pow 2 (pairs N)) && Nat.beq (Nat.add r (entryAt T i)) (Nat.sub (Nat.pow 2 (pairs N)) 1)))

def okHint (allow : Nat → Nat → Bool) (sym : Bool) (T cnt N c h : Nat) : Bool :=
  force (Nat.land h 32767) fun i => force (Nat.shiftRight h 16) fun p => Nat.beq (orBits p N) (Nat.sub (Nat.pow 2 N) 1) &&
    force (relabel c p (pairs N)) fun r =>
      bif Nat.ble 32752 i then okReg allow N r (Nat.sub i 32752) else okEntry sym T cnt N r i (Nat.land (Nat.shiftRight h 15) 1)

/-- The extensions of `a` (`n` vertices) by the masks below `m`. -/
def okExt (allow : Nat → Nat → Bool) (sym : Bool) (T cnt n a H : Nat) : Nat → Bool
  | 0 => true
  | m+1 => force (Nat.add a (Nat.shiftLeft m (pairs n))) (fun c =>
      okHint allow sym T cnt (Nat.succ n) c (Nat.land (Nat.shiftRight H (Nat.mul 40 m)) 1099511627775)) && okExt allow sym T cnt n a H m

def okClasses (allow : Nat → Nat → Bool) (sym : Bool) (T0 T cnt n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | s, H :: l => force (entryAt T0 s) (fun a => okExt allow sym T cnt n a H (Nat.pow 2 n)) && okClasses allow sym T0 T cnt n (Nat.succ s) l

/-- For the main list: a regular graph on seven or more vertices. -/
def allowMain (m _ : Nat) : Bool := Nat.ble 7 m
/-- For the common non-neighbours of a triangle: also what the triangle, an edge or a vertex of it completes to seven or more vertices: degree 2 on
four or more vertices, degree 1 or 0 on six. -/
def allowCap (m d : Nat) : Bool := Nat.ble 7 m || ((Nat.ble 4 m && Nat.beq d 2) || (Nat.ble 6 m && Nat.ble d 1))

end N113
