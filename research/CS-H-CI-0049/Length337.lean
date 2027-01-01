import Pair337
namespace Honest
open Real
noncomputable section
variable {Ω : Type} [Fintype Ω]
def length (p lo hi : Ω → ℝ) := ∑ z, p z * max 0 (hi z-lo z)
theorem width (p q lo hi : Ω → ℝ) (a b : ℝ) (gap : 0 ≤ a-b)
    (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (sp : ∑ z, p z = 1) (sq : ∑ z, q z = 1)
    (h : 15/16 ≤ ∑ z, √(p z)*√(q z))
    (u : miss p a lo hi ≤ 1/20) (v : miss q b lo hi ≤ 1/20) :
    (a-b)/3 ≤ length p lo hi := by
  have k (z : Ω) :
      (a-b)*(4*(√(p z)*√(q z)) - p z - q z -
        3*(if a ∈ Set.Icc (lo z) (hi z) then 0 else p z) -
        3*(if b ∈ Set.Icc (lo z) (hi z) then 0 else q z)) ≤
        3*(p z * max 0 (hi z-lo z)) := by
    have r := sq_nonneg (2*√(p z)-√(q z))
    have s := sq_nonneg (√(p z)-2*√(q z))
    have e := sq_sqrt (hp z)
    have f := sq_sqrt (hq z)
    have t := mul_nonneg (hp z) (le_max_left (0:ℝ) (hi z-lo z))
    split
    · rename_i ha
      split
      · rename_i hb
        have w : a-b ≤ max 0 (hi z-lo z) :=
          le_trans (sub_le_sub ha.2 hb.1) (le_max_right _ _)
        apply le_trans (mul_le_mul_of_nonneg_left (show _ ≤ 3*p z by nlinarith) gap)
        linarith [mul_le_mul_of_nonneg_left w (hp z)]
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos gap (by nlinarith)) (by linarith)
    · split <;> exact le_trans (mul_nonpos_of_nonneg_of_nonpos gap (by nlinarith [hq z])) (by linarith)
  have r := Finset.sum_le_sum (s:=Finset.univ) fun z _ => k z
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,sp,sq] at r
  unfold miss at u v
  unfold length
  linarith only [r,mul_le_mul_of_nonneg_left h gap,mul_le_mul_of_nonneg_left u gap,
    mul_le_mul_of_nonneg_left v gap,gap]
end
end Honest
#print axioms Honest.width
