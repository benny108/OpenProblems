import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- CS-A-ARCH-0047. Bin Huang (0009-0003-6759-8393), assisted by OpenAI Codex.
   Conditional comparison of the constructive work with phase lower bounds. -/
namespace Traffic

-- Z = A J, U = HBM bandwidth times a lower time bound.
theorem excessBound (A M P Z U c E : ℝ)
    (ha : 0 < A) (_hm : 0 < M) (hp : 0 < P) (hz : 0 ≤ Z) (hu : 0 ≤ U)
    (hc : 0 < c) (_he : 0 ≤ E)
    (shape : M ≤ 32*A*c ∨ M ≤ 128*P*c^2)
    (act : A*Z ≤ 18*M*U)
    (joint : P*Z^2 ≤ 432*M*U^2)
    (charge : E*c ≤ 6*Z) : E ≤ 3456*U := by
  apply le_of_mul_le_mul_right _ hc
  apply charge.trans
  rcases shape with l|l
  · apply le_of_mul_le_mul_left _ ha
    have z := mul_le_mul_of_nonneg_right l hu
    linarith
  · have b := mul_le_mul_of_nonneg_right l (sq_nonneg U)
    have q : Z^2 ≤ 55296*c^2*U^2 := by
      apply le_of_mul_le_mul_left _ hp
      linarith
    have t : Z ≤ 236*c*U := by
      by_contra! h
      have f := mul_self_lt_mul_self (by positivity : 0 ≤ 236*c*U) h
      nlinarith only [f,q,mul_nonneg (sq_nonneg c) (sq_nonneg U)]
    linarith [mul_nonneg hc.le hu]

theorem serialBound (H R F D T A J Q L S : ℝ)
    (h : 0 < H) (r : 0 < R) (f : 0 < F) (_d : 0 < D) (_t : 0 ≤ T)
    (transfer : Q + H/D*L ≤ 3459*(H*T))
    (port : S ≤ 23*(A*J)) (activation : A*J ≤ R*T) (compute : J ≤ F*T) :
    Q/H + S/R + J/F + L/D ≤ 3483*T := by
  have a : Q/H + L/D ≤ 3459*T := by
    apply (mul_le_mul_iff_right₀ h).mp
    rw [mul_add,mul_div_cancel₀ _ h.ne',← mul_div_assoc, mul_comm H L,mul_div_assoc]
    linarith
  have b : S/R ≤ 23*T := (div_le_iff₀ r).mpr (by linarith)
  have c : J/F ≤ T := (div_le_iff₀ f).mpr (by linarith)
  linarith

-- V = BKN, Z = A times live products. X and W are the extra
-- activation and (packed plus decoding) charges beyond cold traffic.
theorem outputCharge (A M P V Z i c X W : ℝ)
    (ha : 0 < A) (hm : 0 < M) (_hp : 0 < P) (hv : 0 ≤ V)
    (hc : 0 < c) (hw : 0 ≤ W)
    (density : A*V ≤ 2*Z) (tile : 32*P*c^2 ≤ M) (rows : M ≤ 16*A*c*i)
    (act : X*c ≤ A*V) (packed : W*i ≤ 4*P*V) :
    (X+W)*c ≤ 6*Z := by
  have n : W*c ≤ 2*A*V := by
    apply le_of_mul_le_mul_left _ hm
    calc
      _ ≤ 16*A*c*i*(W*c) := mul_le_mul_of_nonneg_right rows (mul_nonneg hw hc.le)
      _ = (16*A*c^2)*(W*i) := by ring
      _ ≤ (16*A*c^2)*(4*P*V) := mul_le_mul_of_nonneg_left packed (by positivity)
      _ = 32*P*c^2*(2*A*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right tile (by positivity)
  linarith

theorem weightCharge (A V Z c X Y : ℝ)
    (density : A*V ≤ 2*Z) (act : X*c ≤ A*V) (spills : Y*c ≤ 2*A*V) :
    (X+Y)*c ≤ 6*Z := by linarith

end Traffic
