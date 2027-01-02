import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0048.
namespace Tail
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
-- A,B,M are survival values. U,V,W are tail inverse first moments.
theorem gapIdentity (p a b m A B M U V W : K)
    (mid : 2*m = a+b) (left : (p+1)*a*U = p*A)
    (right : (p+1)*b*V = p*B) (center : (p+1)*m*W = p*M) :
    (p+1)*((A-M)-a*(U-W)+b*(W-V)-(M-B)) = A+B-2*M := by
  have eq : (p+1)*(a+b)*W = 2*(p*M) := by
    rw [← mid, ← center]
    ring
  linarith
theorem saturation (p b B V : K) (right : (p+1)*b*V = p*B) :
    (p+1)*(B-b*V) = B := by linarith
theorem exchange (u v coarse fine : K) (weight : v < u) (gain : fine < coarse) :
    u*fine+v*coarse < u*coarse+v*fine := by
  nlinarith [mul_pos (sub_pos.mpr weight) (sub_pos.mpr gain)]
end Tail
#print axioms Tail.gapIdentity
#print axioms Tail.saturation
#print axioms Tail.exchange
