import N46.CovEval
import N46.Hints0
import N46.Flag

/-! The checker refuses changed data (`check_n46.sh` compiles this file; nothing uses it). -/

namespace N46

set_option maxRecDepth 100000

/-- The empty graph on eight vertices, which has a regular six, is not accepted as a window. -/
example : check 0 = false := by decide +kernel
/-- Neither is the complete graph. -/
example : check (2 ^ 28 - 1) = false := by decide +kernel
/-- The true hints of the first class pass, and fail when one pair of the class is changed, .. -/
example : okClasses cls7 winTab numWin 7 0 (hints7_0.take 1) = true := by decide +kernel
example : okClasses (cls7 ^^^ 1) winTab numWin 7 0 (hints7_0.take 1) = false := by decide +kernel
/-- .. when the first of the hints is changed, .. -/
example : okClasses cls7 winTab numWin 7 0 ((hints7_0.take 1).map (· ^^^ 2 ^ 16)) = false := by decide +kernel
/-- .. and when the table of windows is empty. -/
example : okClasses cls7 0 0 7 0 (hints7_0.take 1) = false := by decide +kernel
/-- A graph on six vertices that is not regular (one edge) marked as regular is found. -/
example : okReg 2 = true := by decide +kernel
example : degrees 1 6 = false := by decide +kernel
/-- One bit changed in a packed vector: too large or no longer the same from both ends. -/
example : okVec (vecAt vec0 0) = true := by decide +kernel
example : okVec (vecAt vec0 0 ^^^ 1) = false := by decide +kernel
/-- Two vertices of a flag exchanged that must not be (a root and a tail vertex: codes 1 and 2^9): different vectors. -/
example : same 1 (2 ^ 9) = false := by decide +kernel

end N46
