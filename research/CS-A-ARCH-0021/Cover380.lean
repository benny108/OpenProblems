import Mathlib.Analysis.Real.Sqrt
namespace Eviction
theorem side (D far others cap : ℕ)
    (witness : others < D) (last : far ≤ cap) :
    others + far ≤ D-1 + cap := by omega

theorem pivot (M D m left right : ℕ) (hp : 1 ≤ M) (hd : 1 ≤ D)
    (hm : m ≤ M) (ht : m ≤ D)
    (hl : left ≤ D-1+m) (hr : right ≤ D-1+m) :
    M*(left+right)+2*D ≤ 4*M*D := by
  have one : M*m + D ≤ M*D+M := by
    by_cases h : D ≤ M
    · have := Nat.mul_le_mul_left M ht
      omega
    · have := Nat.mul_le_mul_left (M-1) (le_of_not_ge h)
      have h' := Nat.mul_le_mul_left M hm
      rw [Nat.sub_mul, Nat.sub_mul] at this
      simp only [one_mul] at this
      nlinarith
  have h : left+right+2 ≤ 2*D+2*m := by omega
  nlinarith [Nat.mul_le_mul_left M h]
#print axioms pivot
end Eviction
