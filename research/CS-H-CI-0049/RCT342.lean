import Trial342
namespace Honest
noncomputable section
variable {I J : Type} [Fintype J] [DecidableEq J]
def potential (z : J → Bool) (j : J) (a : Bool) : ℝ := (1+sign a * sign (z j))/2
def recorded (z a : J → Bool) (j : J) := potential z j (a j)
omit [Fintype J] [DecidableEq J] in
lemma recover (z a : J → Bool) (j : J) :
    sign (a j)*(2*recorded z a j-1) = obs z j := by
  unfold recorded potential obs
  cases h : a j <;> cases k : z j <;> norm_num [sign]
lemma cate (x : J → I) (g : I → ℝ) (h : ∀ i, |g i| ≤ 1) (j : J) :
    ∑ z, law x g z * (potential z j true - potential z j false) = g (x j) := by
  have D := binary x g h
  have u := D.unbiased j
  unfold noise at u
  simp_rw [mul_sub] at u
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,D.total,one_mul] at u
  have v (z : J → Bool) : potential z j true - potential z j false = obs z j := by
    cases k : z j <;> norm_num [potential,obs,sign,k]
  simp_rw [v]
  exact sub_eq_zero.mp u
#print axioms Honest.cate
#print axioms Honest.recover
