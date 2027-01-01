import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- CS-A-ARCH-0043, Bin Huang (0009-0003-6759-8393), assisted by Codex.
   Uniqueness of rational scores in the last feasible search interval. -/
namespace Rollback

theorem grid_order (a b c d D z : ℕ) (_hb : 0 < b) (hd : 0 < d)
    (bD : b ≤ D) (dD : d ≤ D)
    (lo : z*b < a*(D^2+1)) (hi : c*(D^2+1) ≤ (z+1)*d) :
    c*b ≤ a*d := by
  by_contra! h
  have bound := Nat.mul_le_mul bD dD
  have small : b*d < D^2+1 := by rw [sq];omega
  have x := Nat.mul_le_mul_right (D^2+1) (Nat.succ_le_of_lt h)
  have y := Nat.mul_lt_mul_of_pos_right lo hd
  have w := Nat.mul_le_mul_right b hi
  nlinarith only [x,y,w,small]

theorem grid_equal (a b c d D z : ℕ) (hb : 0 < b) (hd : 0 < d)
    (bD : b ≤ D) (dD : d ≤ D)
    (l₁ : z*b < a*(D^2+1)) (u₁ : a*(D^2+1) ≤ (z+1)*b)
    (l₂ : z*d < c*(D^2+1)) (u₂ : c*(D^2+1) ≤ (z+1)*d) :
    a*d = c*b :=
  le_antisymm (grid_order c d a b D z hd hb dD bD l₂ u₁)
    (grid_order a b c d D z hb hd bD dD l₁ u₂)

end Rollback
