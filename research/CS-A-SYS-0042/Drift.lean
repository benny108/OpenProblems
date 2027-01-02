import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Backlog
open Finset
variable {I : Type} [Fintype I]

-- z=r^W, m i=r^(arrival-service), with r>1.
-- max 1 (z*m i) represents the reflected workload exactly.
theorem step (z h α b : ℚ) (p m v : I → ℚ)
    (hm : ∀ i, 0 ≤ m i) (hz : 1 ≤ z) (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i)
    (drift : ∑ i, p i*v i*m i ≤ α*h)
    (floorCost : ∑ i, p i*v i*max 0 (1-m i) ≤ b) :
    ∑ i, p i*v i*max 1 (z*m i) ≤ α*(z*h)+b := by
  have localBound : ∀ i, max 1 (z*m i) ≤ z*m i + max 0 (1-m i) := by
    intro i
    apply max_le
    · have t := le_max_right (0:ℚ) (1-m i)
      nlinarith [hm i]
    · exact le_add_of_nonneg_right (le_max_left _ _)
  calc
    _ ≤ ∑ i, (z*(p i*v i*m i)+p i*v i*max 0 (1-m i)) := by
      apply sum_le_sum
      intro i _
      linarith [mul_le_mul_of_nonneg_left (localBound i) (mul_nonneg (hp i) (hv i))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      linarith [mul_le_mul_of_nonneg_left drift (show 0 ≤ z by linarith)]

theorem invariant (F : ℕ → ℚ) (α b M : ℚ) (ha : 0 ≤ α)
    (init : F 0 ≤ M) (budget : b ≤ (1-α)*M)
    (recurrence : ∀ t, F (t+1) ≤ α*F t+b) :
    ∀ t, F t ≤ M := by
  intro t
  induction t with
  | zero => exact init
  | succ t ih => linarith [recurrence t,mul_le_mul_of_nonneg_left ih ha]

theorem joint (p value : I → ℚ) (miss : I → Prop) [DecidablePred miss]
    (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ value i)
    (L M : ℚ) (hl : 0 < L) (event : ∀ i, miss i → L ≤ value i)
    (moment : ∑ i, p i*value i ≤ M) :
    (∑ i, if miss i then p i else 0) ≤ M/L := by
  rw [le_div_iff₀ hl,sum_mul]
  refine le_trans (sum_le_sum ?_) moment
  intro i _
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (event i h) (hp i)
  · rw [zero_mul]
    exact mul_nonneg (hp i) (hv i)
end Backlog
#print axioms Backlog.step
#print axioms Backlog.invariant
#print axioms Backlog.joint
