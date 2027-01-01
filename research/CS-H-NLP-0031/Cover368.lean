import Mathlib.Analysis.Complex.Exponential
namespace Coverage
theorem residual (h : ℕ) (hh : 0 < h) (B : ℝ) (hb : 0 ≤ B)
    (r : ℕ → ℝ) (start : r 0 = B)
    (step : ∀ i, i < h → r (i+1) ≤ (1-1/(h:ℝ))*r i) :
    8*r h ≤ 3*B := by
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hn : (h:ℝ) ≠ 0 := by positivity
  have aux : ∀ i, i ≤ h → r i ≤ Real.exp (-(1/(h:ℝ))*i)*B := by
    intro i hi
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have a : 0 ≤ 1-1/(h:ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hp (by positivity))
      have b : 1-1/(h:ℝ) ≤ Real.exp (-(1/(h:ℝ))) := by
        linarith [Real.add_one_le_exp (-(1/(h:ℝ)))]
      refine (step i hi).trans ?_
      rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, mul_comm (Real.exp _), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) a).trans
        (mul_le_mul_of_nonneg_right b (by positivity))
  have e := aux h le_rfl
  rw [neg_mul, div_mul_cancel₀ _ hn, Real.exp_neg] at e
  have v : (Real.exp 1)⁻¹ ≤ 3/8 := by
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/32+1) (Real.add_one_le_exp (1/32)) 32
    rw [← Real.exp_nat_mul] at q
    norm_num at q
    linarith
  linarith [mul_le_mul_of_nonneg_right v hb]

theorem ratio (A B k h d e opt : ℕ) (hk : h ≤ k)
    (upper : opt + h ≤ B+k+d+e)
    (lower : 5*B+8*k ≤ 8*A+8*h ∨ opt ≤ A) :
    5*opt ≤ 8*A+5*(d+e) := by omega
#print axioms residual
#print axioms ratio
end Coverage
