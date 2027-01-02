import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Grouped
open Finset

theorem budget (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : 16*a ≤ (n:ℝ)-1) :
    4*a+((n:ℝ)-2*↑(n/3 : ℕ)) ≤ 4*↑(n/3 : ℕ) := by
  have e : 5*n ≤ 24*(n/3)+1 := by omega
  have f : 5*(n:ℝ) ≤ 24*↑(n/3 : ℕ)+1 := by exact_mod_cast e
  linarith

theorem moment (a l j x y z : ℝ) (ha : 0 ≤ a) (hj : 0 ≤ j)
    (recurrence : (a+j+l)*y = (a+j)*x) (xy : y ≤ x) (yz : z ≤ y) :
    a*(x+2*y+z) ≤ (4*a+l)*y := by
  linarith [mul_le_mul_of_nonneg_left xy hj, mul_le_mul_of_nonneg_left yz ha]

theorem coefficient {I : Type} [Fintype I] (a l b : ℝ) (w x y z : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i)
    (hb : 0 < b) (hj : 0 < ∑ i, w i*y i)
    (term : ∀ i, a*(x i+2*y i+z i) ≤ (4*a+l)*y i)
    (size : 4*a+l ≤ 4*b) :
    a*(∑ i, w i*(x i+2*y i+z i))/(4*b*(∑ i, w i*y i)) ≤ 1 := by
  rw [div_le_iff₀ (by positivity),one_mul,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left ((term i).trans
    (mul_le_mul_of_nonneg_right size (hy i))) (hw i)
  linarith

theorem balance (a b B J : ℝ) (ha : 0 < a) (hb : 0 < b) (hj : 0 < J) :
    B - 2 * (2*b*(a*B/(4*b*J))*(1/a)*J) = 0 := by
  field_simp
  ring
end Grouped
#print axioms Grouped.budget
#print axioms Grouped.moment
#print axioms Grouped.coefficient
#print axioms Grouped.balance
