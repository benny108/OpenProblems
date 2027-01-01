import Mathlib.Analysis.Real.Sqrt
namespace ForestBudget
open Finset
theorem singletonRemoval {W : Type} (S : Finset W) (uses : W → ℕ)
    (k : ℕ) (budget : S.card ≤ k) :
    (∑ w ∈ S, uses w) ≤ k + ∑ w ∈ S, (uses w - 1) := by
  calc
    _ ≤ ∑ w ∈ S, (1 + (uses w - 1)) := sum_le_sum fun w _ => by omega
    _ ≤ _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]; omega

theorem recoverGain (k n selected nodes used tiled : ℕ)
    (budget : selected ≤ k) (pruned : used ≤ selected)
    (tiling : nodes ≤ tiled) (size : nodes + k ≤ n + selected) :
    nodes + k - selected ≤ min n (tiled + (k-used)) := by omega
#print axioms singletonRemoval
#print axioms recoverGain
end ForestBudget
