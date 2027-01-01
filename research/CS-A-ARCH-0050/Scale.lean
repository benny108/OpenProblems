import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/- OP-AR1717. Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Progressive
open Finset
noncomputable section
variable {ι : Type} [Fintype ι]

def mass (w y : ι → ℝ) := ∑ i, w i * (y i)^2
def cross (w x y : ι → ℝ) := ∑ i, w i * x i * y i
def loss (w x y : ι → ℝ) (a : ℝ) := ∑ i, w i * (x i - a*y i)^2

theorem expand (w x y : ι → ℝ) (a : ℝ) :
    loss w x y a = mass w x + a^2 * mass w y - 2*a*cross w x y := by
  unfold loss mass cross
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem positiveMass (w x y : ι → ℝ) (h : ∀ i, 0 ≤ w i)
    (c : 0 < cross w x y) : 0 < mass w y := by
  by_contra! t
  apply c.not_ge
  apply sum_nonpos
  intro i _
  have z : w i * (y i)^2 ≤ 0 :=
    (single_le_sum (f:=fun j => w j * (y j)^2)
      (fun j _ => mul_nonneg (h j) (sq_nonneg _)) (mem_univ i)).trans t
  have e := le_antisymm z (mul_nonneg (h i) (sq_nonneg _))
  rcases mul_eq_zero.mp e with g | g
  · simp [g]
  · simp [sq_eq_zero_iff.mp g]

theorem minimize (w x y : ι → ℝ) (h : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 < a) :
    loss w x (fun _ => 0) 1 ≤ loss w x y a ∨
    (0 < cross w x y / mass w y ∧
      loss w x y (cross w x y / mass w y) ≤ loss w x y a) := by
  by_cases c : 0 < cross w x y
  · have p := positiveMass w x y h c
    right
    refine ⟨div_pos c p,?_⟩
    rw [expand,expand]
    let r := cross w x y / mass w y
    have e : cross w x y = r * mass w y := (div_mul_cancel₀ _ p.ne').symm
    change mass w x + r^2 * mass w y - 2*r*cross w x y ≤ _
    rw [e]
    linarith only [mul_nonneg (sq_nonneg (a-r)) p.le]
  · left
    have m : 0 ≤ mass w y := sum_nonneg fun i _ => mul_nonneg (h i) (sq_nonneg _)
    rw [expand,expand]
    simp only [mass,cross,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      sum_const_zero,add_zero,sub_zero]
    unfold mass cross at *
    linarith [mul_nonneg (sq_nonneg a) m,mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt c)]
end
end Progressive
