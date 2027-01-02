import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Envelope
open Finset
variable {S E : Type} [Fintype E]

-- Edges indexed by destination j, with source src j e. Zero probability
-- padding permits different numbers of incoming transitions per state.
theorem invariant (src : S → E → S) (p : S → E → ℚ) (x : S → E → ℤ)
    (T : ℕ → S → ℤ → ℚ) (h : S → ℚ) (r : ℚ)
    (hr : 0 < r) (hp : ∀ j e, 0 ≤ p j e)
    (initial : ∀ j k, T 0 j k ≤ h j*r^(-k))
    (boundary : ∀ t j k, k ≤ 0 → T t j k ≤ h j*r^(-k))
    (step : ∀ t j k, 0 < k → T (t+1) j k =
      ∑ e, p j e * T t (src j e) (k-x j e))
    (super : ∀ j, (∑ e, p j e * h (src j e) * r^(x j e)) ≤ h j) :
    ∀ t j k, T t j k ≤ h j*r^(-k) := by
  intro t
  induction t with
  | zero => exact initial
  | succ t ih =>
    intro j k
    rcases le_or_gt k 0 with hk|hk
    · exact boundary _ _ _ hk
    rw [step t j k hk]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (super j) (zpow_pos hr (-k)).le)
    rw [sum_mul]
    apply sum_le_sum
    intro e _
    calc
      _ ≤ p j e*(h (src j e)*r^(-(k-x j e))) :=
        mul_le_mul_of_nonneg_left (ih _ _) (hp _ _)
      _ = _ := by
        rw [show -(k-x j e) = x j e + -k by omega,zpow_add₀ hr.ne']
        ring

theorem reflected (w x k : ℤ) (hk : 0 < k) :
    k ≤ max 0 (w+x) ↔ k-x ≤ w := by omega

theorem least (K : E → E → ℚ) (a b : E → ℚ)
    (pos : ∀ i j, 0 ≤ K i j)
    (ha : ∀ i, ∑ j, K i j*a j ≤ a i)
    (hb : ∀ i, ∑ j, K i j*b j ≤ b i) :
    ∀ i, ∑ j, K i j*min (a j) (b j) ≤ min (a i) (b i) := by
  intro i
  exact le_min ((sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (pos i j)).trans (ha i))
    ((sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (pos i j)).trans (hb i))
-- Edge-specific slack. The edge law conditional on mode must not
-- depend on workload, or it must supply valid joint upper weights.
theorem risk (T : E → ℤ → ℚ) (mass h p : E → ℚ) (slack : E → ℤ) (r : ℚ)
    (hp : ∀ i, 0 ≤ p i) (cap : ∀ i k, T i k ≤ mass i)
    (tail : ∀ i k, T i k ≤ h i*r^(-k)) :
    (∑ i, p i*T i (slack i+1)) ≤
      ∑ i, p i*min (mass i) (h i*r^(-(slack i+1))) := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (le_min (cap i _) (tail i _)) (hp i)

end Envelope
#print axioms Envelope.invariant
#print axioms Envelope.least
#print axioms Envelope.risk
