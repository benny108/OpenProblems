import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
open Finset
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0044.
namespace IdlePlacement
variable {V : Type} [Fintype V] {p : ℕ}
def load (w : V → ℕ) (a : V → Fin p) (i : Fin p) :=
  ∑ v, if a v = i then w v else 0

theorem idle_bound (w : V → ℕ) (a : V → Fin p) (j : Fin p) (T : ℕ)
    (h : ∀ i, load w a i ≤ T) :
    load w (fun _ => j) j = ∑ v, w v ∧
    ∀ i, load w (fun _ => j) i ≤ p * T := by
  have ht : (∑ v, w v) ≤ p * T := by
    calc
      _ = ∑ i, load w a i := by
        unfold load
        rw [sum_comm]
        simp
      _ ≤ ∑ _i : Fin p, T := sum_le_sum fun i _ => h i
      _ = _ := by simp
  constructor
  · simp [load]
  intro i
  by_cases e : j = i
  · simpa [load, e] using ht
  · simp [load, e]
end IdlePlacement
#print axioms IdlePlacement.idle_bound
