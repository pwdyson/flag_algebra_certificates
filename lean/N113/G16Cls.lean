/-! Sizes and degrees of the sets that must not occur in the (4,5) case, at least six vertices. -/

namespace N113.G16

def allow (m d : Nat) : Bool := ((Nat.beq m 4 && Nat.beq d 3) || (Nat.beq m 5 && Nat.beq d 0)) || Nat.ble 6 m

end N113.G16
