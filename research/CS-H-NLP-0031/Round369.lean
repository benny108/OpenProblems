import Mathlib.Analysis.Real.Sqrt
namespace LabelBudget
theorem localIsolation (a x b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l : a+x ≤ 1) (r : x+b ≤ 1) :
    x / 2 + 2*x^2 ≤ 3*(x*(1-a)*(1-b)) + (x*a + x*b) := by
  have h := mul_le_mul (show x ≤ 1-a by linarith) (show x ≤ 1-b by linarith) hx
    (show 0 ≤ 1-a by linarith)
  nlinarith [mul_nonneg hx (mul_nonneg ha hb), mul_le_mul_of_nonneg_left h hx,
    mul_nonneg hx (sq_nonneg (x-1/2))]

theorem truncation (d : ℝ) : 32 * max d 0 ≤ (d+8)^2 := by
  rcases le_total d 0 with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (d+8)]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (d-8)]

theorem expectedLoss (h v m loss : ℝ) (hh : 64 ≤ h)
    (hv : v ≤ h) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (charge : 32*loss ≤ v+(m+8)^2) :
    2048*loss ≤ 145*h := by nlinarith

theorem ratio (X I charge value : ℝ) (iso : X ≤ 6*I)
    (trunc : 2048*charge ≤ 145*X) (score : (X+I)/2-charge ≤ value) :
    3149*X ≤ 6144*value := by linarith
#print axioms localIsolation
#print axioms expectedLoss
#print axioms ratio
end LabelBudget
