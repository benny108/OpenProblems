import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Rat
-- CS-A-ARCH-0049. Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Guard
def good (y x : ℚ) : Prop := (y = 0 ∧ x = 0) ∨ 2^52 * |y-x| < |x|

theorem sharp (y r : ℚ) (hr : 0 ≤ r) :
    (∀ x, |y-x| ≤ r → good y x) ↔ (y = 0 ∧ r = 0) ∨ (2^52+1)*r < |y| := by
  constructor
  · intro h
    by_cases b : |y| ≤ r
    · have z := h 0 (by simpa using b)
      have e : y = 0 := by
        rcases z with a|a
        · exact a.1
        · rw [abs_zero] at a
          have t := abs_nonneg (y-0)
          linarith
      subst y
      have g := h r (by simp [abs_of_nonneg hr])
      left
      refine ⟨rfl,?_⟩
      rcases g with g|g
      · exact g.2
      · simp [abs_of_nonneg hr] at g
        linarith
    right
    rcases le_total 0 y with s|s
    · rw [abs_of_nonneg s] at b ⊢
      have g := h (y-r) (by rw [sub_sub_cancel,abs_of_nonneg hr])
      rcases g with g|g
      · linarith [g.1]
      · rw [sub_sub_cancel,abs_of_nonneg hr,abs_of_nonneg (by linarith : 0 ≤ y-r)] at g
        linarith
    · rw [abs_of_nonpos s] at b ⊢
      have g := h (y+r) (by simp [abs_of_nonneg hr])
      rcases g with g|g
      · linarith [g.1]
      · rw [show y-(y+r) = -r by linarith,abs_neg,abs_of_nonneg hr,
          abs_of_nonpos (by linarith : y+r ≤ 0)] at g
        linarith
  · rintro (⟨rfl,rfl⟩|g) x hx
    · left
      simpa using hx
    right
    have t := abs_add_le (y-x) x
    rw [sub_add_cancel] at t
    linarith

-- Units of 2^(-1075). Every finite binary64 is an even integer here.
theorem halfQuantum (k : ℤ) : ¬ good (2*(k:ℚ)) 1 := by
  rintro (a|a)
  · norm_num at a
  rw [abs_of_pos (show (0:ℚ) < 1 by norm_num)] at a
  rcases le_or_gt k 0 with l|l
  · have h : (k:ℚ) ≤ 0 := by exact_mod_cast l
    linarith [neg_le_abs (2*(k:ℚ)-1)]
  · have h : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [le_abs_self (2*(k:ℚ)-1)]
end Guard
#print axioms Guard.sharp
#print axioms Guard.halfQuantum
