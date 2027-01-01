import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Real.Sqrt
namespace FixedFeatures
variable {X J : Type} [Fintype X] [Fintype J]
open Finset
theorem lower (F : X → J → ℝ)
    (h : ∀ f : X → Bool, ∃ w : J → ℝ, ∀ x, f x = true ↔ ∑ j, F x j * w j < 0) :
    Fintype.card X ≤ Fintype.card J := by
  classical
  let L : (X → ℝ) →ₗ[ℝ] (J → ℝ) := {
    toFun := fun v j => ∑ x, v x * F x j
    map_add' := by intros; funext j; simp [add_mul, sum_add_distrib]
    map_smul' := by intros; funext j; simp [mul_sum,mul_assoc] }
  have ker : ∀ v, L v = 0 → ∀ x, v x ≤ 0 := by
    intro v hv
    obtain ⟨w,hw⟩ := h (fun x => decide (0 < v x))
    simp only [decide_eq_true_eq] at hw
    have zero : ∑ x, v x * (∑ j, F x j * w j) = 0 := by
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      rw [← sum_mul]
      change L v j * w j = 0
      simp [hv]
    intro x
    by_contra! hx
    have neg : ∑ y, v y * (∑ j, F y j * w j) < 0 := by
      apply sum_neg'
      · intro y _
        by_cases hy : 0 < v y
        · exact (mul_neg_of_pos_of_neg hy ((hw y).mp hy)).le
        · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hy)
            (le_of_not_gt (mt (hw y).mpr hy))
      · exact ⟨x,mem_univ _,mul_neg_of_pos_of_neg hx ((hw x).mp hx)⟩
    exact (ne_of_lt neg) zero
  have inj : Function.Injective L := by
    intro v u he
    funext x
    exact le_antisymm (sub_nonpos.mp (ker (v-u) (by rw [map_sub,he,sub_self]) x))
      (sub_nonpos.mp (ker (u-v) (by rw [map_sub,he,sub_self]) x))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

theorem heads (n k : ℕ)
    (F : (Fin n → Bool) → Option (Fin k × Fin n) → ℝ)
    (h : ∀ f : (Fin n → Bool) → Bool, ∃ w : Option (Fin k × Fin n) → ℝ,
      ∀ x, f x = true ↔ ∑ j, F x j * w j < 0) :
    2^n ≤ k*n+1 := by
  simpa [Fintype.card_fun] using lower F h
#print axioms heads
end FixedFeatures

namespace FixedFeatures
open Finset
theorem affineRatio {n : ℕ} (a b : ℝ) (u v : Fin n → ℝ) (x : Fin n → ℝ)
    (hb : 0 < b) (hd : 0 < b + ∑ i, v i*x i) :
    (a + ∑ i, u i*x i)/(b + ∑ i, v i*x i) =
      a/b + ∑ i, (x i/(b + ∑ j, v j*x j)) * (u i - a/b*v i) := by
  have eq : ∀ i, x i/(b + ∑ j, v j*x j) * (u i - a/b*v i) =
      (u i*x i - a/b*(v i*x i))/(b + ∑ j, v j*x j) := by
    intro i
    ring
  simp_rw [eq]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_sub_distrib, ← mul_sum]
  field_simp
  ring
#print axioms affineRatio
end FixedFeatures
