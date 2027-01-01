import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
/- Bin Huang (@benny108), assisted by OpenAI Codex. OP-AR1717.
   Values in half units. Each function takes an input label and returns
   the corresponding contribution to the unnormalized squared error. -/
namespace Prefix554
noncomputable section
def encode : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 1
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 14
  | 14 => 15
  | 15 => 13
  | _ => 0
def decode : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 7
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 15
  | 14 => 13
  | 15 => 14
  | _ => 0
theorem lossless : ∀ i : Fin 16, decode (encode i.val) = i.val ∧ encode (decode i.val) = i.val := by decide
def loss (y : ℕ → ℝ) : ℝ :=
  512*((0) - y 0)^2 +
  384*((1) - y 1)^2 +
  288*((2) - y 2)^2 +
  192*((3) - y 3)^2 +
  128*((4) - y 4)^2 +
  64*((6) - y 5)^2 +
  32*((8) - y 6)^2 +
  1*((12) - y 7)^2 +
  512*((0) - y 8)^2 +
  384*((-1) - y 9)^2 +
  288*((-2) - y 10)^2 +
  192*((-3) - y 11)^2 +
  128*((-4) - y 12)^2 +
  64*((-6) - y 13)^2 +
  32*((-8) - y 14)^2 +
  1*((-12) - y 15)^2
def native2 : ℕ → ℝ
  | 0 => 1
  | 1 => 6
  | 2 => -3
  | 3 => -8
  | _ => 0
theorem better2 (r : ℕ → ℝ) :
    loss (fun i => (2/3)*native2 (encode i / 4)) < loss (fun i => r (i / 4)) := by
  norm_num [loss,encode,native2]
  linarith only [sq_nonneg (r 0 - (1536:ℝ)/1376),
    sq_nonneg (r 1 - (1164:ℝ)/225),
    sq_nonneg (r 2 - (-1536:ℝ)/1376),
    sq_nonneg (r 3 - (-1164:ℝ)/225)]
def native3 : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | 2 => 6
  | 3 => 12
  | 4 => -2
  | 5 => -4
  | 6 => -8
  | 7 => -12
  | _ => 0
theorem better3 (r : ℕ → ℝ) :
    loss (fun i => (1/2)*native3 (encode i / 2)) < loss (fun i => r (i / 2)) := by
  norm_num [loss,encode,native3]
  linarith only [sq_nonneg (r 0 - (384:ℝ)/896),
    sq_nonneg (r 1 - (1152:ℝ)/480),
    sq_nonneg (r 2 - (896:ℝ)/192),
    sq_nonneg (r 3 - (268:ℝ)/33),
    sq_nonneg (r 4 - (-384:ℝ)/896),
    sq_nonneg (r 5 - (-1152:ℝ)/480),
    sq_nonneg (r 6 - (-896:ℝ)/192),
    sq_nonneg (r 7 - (-268:ℝ)/33)]
end
end Prefix554
