import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace LiftParity
noncomputable def coeff (n a : ℝ) := (3*a+n-2+a*(a+1)/(a+n-1))/4

theorem equalize (n a x y z : ℝ) (ha : 0 < a)
    (lo : a*x = (a+n-2)*y) (hi : z = (a+1)/(a+n-1)*y) :
    x-(1+coeff n a/a)*y+z = 3*(coeff n a/a-1)*y := by
  rw [hi]
  unfold coeff
  apply (mul_right_cancel₀ ha.ne')
  have aux : a*(a+1)/(a+n-1) = a*((a+1)/(a+n-1)) := by ring
  rw [aux]
  field_simp
  grind

theorem limitSix (n a : ℝ) (hn : 6 ≤ n) (ha : 0 < a) : 1 < coeff n a := by
  unfold coeff
  have p : 0 < a+n-1 := by linarith
  linarith [show 0 < a*(a+1)/(a+n-1) by positivity]
end LiftParity
#print axioms LiftParity.equalize
#print axioms LiftParity.limitSix
