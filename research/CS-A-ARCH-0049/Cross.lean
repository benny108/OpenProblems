import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
-- CS-A-ARCH-0049. Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Cross
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def time (c b x : K) := max c (b/x)
theorem pair (c b d a x : K) (hx : 0 < x) :
    time c b x < time d a x ↔
    (c < d ∨ c*x < a) ∧ (b < d*x ∨ b < a) := by
  unfold time
  rw [max_lt_iff,lt_max_iff,lt_max_iff,lt_div_iff₀ hx,div_lt_iff₀ hx,div_lt_div_iff_of_pos_right hx]

def fused (x : ℚ) := min (time 5 1 x) (time 2 5 x)
def separate (x : ℚ) := min (time 3 3 x) (time 1 7 x)

theorem switches :
    fused (1/2) < separate (1/2) ∧ separate 1 < fused 1 ∧
    fused 2 < separate 2 ∧ separate 4 < fused 4 := by
  norm_num [fused,separate,time,min_def,max_def]
theorem intervals (x : ℚ) (hx : 0 < x) :
    fused x < separate x ↔ x < 3/5 ∨ (5/3 < x ∧ x < 7/2) := by
  unfold fused separate
  rw [min_lt_iff,lt_min_iff,lt_min_iff]
  simp only [pair _ _ _ _ _ hx]
  norm_num
  constructor
  · intro h
    rcases h with a|b
    · left; linarith
    · right; constructor <;> linarith
  · rintro (h|⟨h,g⟩)
    · left; constructor <;> linarith
    · right; repeat' constructor <;> linarith
end Cross
#print axioms Cross.pair
#print axioms Cross.intervals
