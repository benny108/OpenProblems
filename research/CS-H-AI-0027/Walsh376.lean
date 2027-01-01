import Mathlib.Analysis.Real.Sqrt
namespace ShellBlocks
variable {G I : Type} [Fintype G] [Fintype I]
def coeff (χ f : G → ℚ) := ∑ x, χ x * f x

theorem block (shift : G → G ≃ G) (χ : G → ℚ)
    (law : ∀ y x, χ x = χ (shift y x) * χ y)
    (K : I → I → G → ℚ) (w : I → G → ℚ) (i : I) :
    coeff χ (fun x => ∑ j, ∑ y, K i j (shift y x) * w j y) =
      ∑ j, coeff χ (K i j) * coeff χ (w j) := by
  unfold coeff
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]
  apply Fintype.sum_equiv (shift y)
  intro x
  rw [law y x]
  ring
#print axioms block
end ShellBlocks
