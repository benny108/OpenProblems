import Mathlib.Analysis.Real.Sqrt
namespace WaveClip
open Finset
theorem clippedGap (peak avg : ℕ → ℚ) (n : ℕ)
    (link : ∀ i, i < n → peak (i+1) ≤ avg i) (last : 0 ≤ peak n) :
    ∑ i ∈ range n, peak i ≤ peak 0 + ∑ i ∈ range n, avg i := by
  have h : ∑ i ∈ range n, peak (i+1) ≤ ∑ i ∈ range n, avg i :=
    sum_le_sum fun i hi => link i (mem_range.mp hi)
  have h' := sum_range_succ' peak n
  rw [sum_range_succ] at h'
  linarith

theorem profileBound (candidate excess work cutoff reference : ℚ)
    (p : ℕ) (pos : 0 < p)
    (split : candidate ≤ excess + work + cutoff)
    (dominance : excess + work ≤ reference)
    (head : (p:ℚ)*cutoff ≤ reference) :
    (p:ℚ)*candidate ≤ ((p:ℚ)+1)*reference := by
  have h : candidate ≤ reference + cutoff := by linarith
  have hp : (0:ℚ) ≤ p := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hp]
#print axioms clippedGap
#print axioms profileBound
end WaveClip
