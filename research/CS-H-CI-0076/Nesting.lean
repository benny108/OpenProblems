import Full283
open Boundless.Curated.CS_H_CI_0076
namespace Tail
variable {I : Type} [Fintype I]
theorem nesting (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (d e : I → ℝ) :
    risk P.p t d + risk P.p t e ≤ risk P.p t (d+e) ∧
    -risk P.p t (-(d+e)) ≤ -risk P.p t (-d) + -risk P.p t (-e) := by
  refine ⟨superadd P t ht hu d e, ?_⟩
  have h := superadd P t ht hu (-d) (-e)
  rw [show -(d+e) = -d + -e by exact neg_add d e]
  linarith
#print axioms nesting
end Tail
