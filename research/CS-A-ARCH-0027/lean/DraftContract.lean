import Boundless.Problems.ReserveLean.W49ArchMultidraftVerifier
import Mathlib.Analysis.Real.Sqrt
-- Bin Huang, assisted by OpenAI Codex. Independent proposed batch theorem.
namespace DraftContract
open BoundlessResearch.Round49.MultiDraft
abbrev Rows (m v n : ℕ) := Fin m → Draft v n × Fin v
variable {m v n : ℕ}

def hits (r : Rows m v n) (a : Equiv.Perm (Fin m)) : ℚ :=
  ∑ i, if ∃ j, (r i).1 j = (r (a i)).2 then 1 else 0

def joint (p : Distribution v) (q : Fin n → Distribution v)
    (s : Rows m v n → Equiv.Perm (Fin m)) (x : Draft v n) (a : Fin v) : ℚ :=
  ∑ r : Rows m v n, ∑ i : Fin m, if (r i).1 = x ∧ (r (s r i)).2 = a then
    (∏ l, draftMass q (r l).1 * p.mass (r l).2) / (m:ℚ) else 0

def Guarantee : Prop :=
  ∀ {m v n : ℕ} (p : Distribution v) (q : Fin n → Distribution v)
    (ε : ℚ), 0 < ε → 0 < m → 2*(v:ℚ) ≤ m*ε^2 →
    (∃ s : Rows m v n → Equiv.Perm (Fin m), ∀ r a, hits r a ≤ hits r (s r)) ∧
    ∀ s : Rows m v n → Equiv.Perm (Fin m), (∀ r a, hits r a ≤ hits r (s r)) →
      NearOptimalVerifier p q ε (joint p q s)
end DraftContract
