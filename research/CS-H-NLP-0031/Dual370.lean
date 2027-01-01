import Mathlib.Analysis.Real.Sqrt
namespace JointPath
theorem weakDual {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℚ) (x c : J → ℚ) (b z : I → ℚ)
    (feas : ∀ i, ∑ j, A i j * x j ≤ b i)
    (box : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (pos : ∀ i, 0 ≤ z i) :
    ∑ j, c j * x j ≤ (∑ i, z i * b i) +
      ∑ j, max 0 (c j - ∑ i, z i * A i j) := by
  have h : (∑ j, (∑ i, z i * A i j) * x j) ≤ ∑ i, z i * b i := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (feas i) (pos i)
  refine le_trans ?_ (add_le_add h (le_refl _))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have t := mul_le_mul (le_max_right (0:ℚ) (c j - ∑ i, z i * A i j))
    (box j).2 (box j).1 (le_max_left _ _)
  linarith

theorem bonus (f c r d : ℕ) (raw : d ≤ f) (cap : d ≤ r*c) :
    d ≤ r + (if r = 0 then 0 else c-1) +
      (if r ≤ 1 then 0 else f-c-1) := by
  by_cases hr : r = 0
  · subst r
    simp at cap
    omega
  by_cases h : r = 1
  · subst r
    simp at cap
    simp
    omega
  simp [hr, show ¬r ≤ 1 by omega]
  omega
#print axioms weakDual
#print axioms bonus
end JointPath
