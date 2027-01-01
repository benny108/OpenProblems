import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), assisted by OpenAI Codex.
namespace PrefixAssignment
open Finset
variable {m : ℕ}

theorem optimal (lo actual hi : Fin m → Fin m → ℚ)
    (s : Equiv.Perm (Fin m)) (u v : Fin m → ℚ)
    (lower : ∀ i j, lo i j ≤ actual i j)
    (upper : ∀ i j, actual i j ≤ hi i j)
    (dual : ∀ i j, hi i j ≤ u i + v j)
    (matched : ∀ i, hi i (s i) = u i + v (s i))
    (resolved : ∀ i, hi i (s i) = lo i (s i)) :
    (∀ i, actual i (s i) = lo i (s i)) ∧
    ∀ t : Equiv.Perm (Fin m), ∑ i, actual i (t i) ≤ ∑ i, actual i (s i) := by
  have eq (i : Fin m) : actual i (s i) = lo i (s i) :=
    le_antisymm ((upper i _).trans_eq (resolved i)) (lower i _)
  refine ⟨eq,fun t => ?_⟩
  calc
    _ ≤ ∑ i, (u i + v (t i)) := sum_le_sum fun i _ => (upper i _).trans (dual i _)
    _ = ∑ i, (u i + v (s i)) := by
      rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp t v,Equiv.sum_comp s v]
    _ = _ := sum_congr rfl fun i _ => by rw [eq,← resolved,matched]
end PrefixAssignment
