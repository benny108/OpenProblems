import Mathlib.Tactic.Linarith
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0048.
namespace Gap
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem sharp (a b E : K) (ha : 0 < a) (hab : a ≤ b) :
    (∀ x : K, a ≤ x → x ≤ b → min (x-a) (b-x) ≤ E*x) ↔
    b-a ≤ E*(a+b) := by
  constructor
  · intro h
    have m := h ((a+b)/2) (by linarith) (by linarith)
    rw [min_eq_left (by linarith)] at m
    linarith
  · intro h x lo hi
    have ep : 0 ≤ E := by
      by_contra hh
      have hn := lt_of_not_ge hh
      have := mul_neg_of_neg_of_pos hn (show 0 < a+b by linarith)
      linarith
    rcases le_total (2*x) (a+b) with l|l
    · apply le_trans (min_le_left _ _)
      rcases le_total E 1 with g|g
      · nlinarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr l)]
      · nlinarith [mul_le_mul_of_nonneg_right g (show 0 ≤ x by linarith)]
    · apply le_trans (min_le_right _ _)
      nlinarith [mul_le_mul_of_nonneg_left l ep]
end Gap
#print axioms Gap.sharp
