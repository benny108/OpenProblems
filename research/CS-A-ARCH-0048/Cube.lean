import Mathlib.Tactic.Linarith
-- CS-A-ARCH-0048. Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Cube
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- A,M,Z are survival values at the last stored level, midpoint and virtual endpoint.
theorem corrected (p A M Z grid oldGap tail risk : K)
    (hg : (p+1)*oldGap = A+Z-2*M)
    (ht : (p+1)*tail = A)
    (hr : risk = grid-oldGap+tail) :
    (p+1)*(risk-grid) = 2*M-Z := by
  rw [hr]
  linarith

-- high and low are the weights of the first and last bin respectively.
theorem threshold (high low coarse fine rest cCoarse cFine : K) :
    high*coarse + rest + low*fine + cFine <
    high*fine + rest + low*coarse + cCoarse ↔
    (high-low)*(coarse-fine) < cCoarse-cFine := by
  constructor <;> intro h <;> linarith
end Cube
#print axioms Cube.corrected
#print axioms Cube.threshold
