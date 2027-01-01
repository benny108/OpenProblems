import Mathlib.Analysis.Real.Sqrt
namespace TileBudget
theorem rootBound {I T : Type} [Fintype I] [Fintype T]
    (root weight : I → ℚ) (price : T → ℚ) (cover : I → T → ℚ)
    (hr : ∀ i, 0 ≤ root i) (hp : ∀ t, 0 ≤ price t)
    (hc : ∀ t, ∑ i, root i * cover i t ≤ 1)
    (hw : ∀ i, weight i ≤ ∑ t, cover i t * price t) :
    ∑ i, root i * weight i ≤ ∑ t, price t := by
  calc
    _ ≤ ∑ i, root i * ∑ t, cover i t * price t :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (hr i)
    _ ≤ _ := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro t _
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (hp t) (hc t)
#print axioms rootBound
end TileBudget
