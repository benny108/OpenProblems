import Boundless.Problems.ReserveLean.W49ArchGlobalTreeVerifier
import Mathlib.Analysis.Real.Sqrt
-- Bin Huang, assisted by OpenAI Codex. Independent proposed batch theorem.
namespace TreeContract
open BoundlessResearch.Round49.TreeVerifier
abbrev Rows (m k v h : ℕ) := Fin m → Fin k × Path v h
variable {m k v h : ℕ}

def score (T : Fin k → Tree v) (r : Rows m k v h) (a : Equiv.Perm (Fin m)) :=
  ∑ i, acceptedLength (T (r i).1) (r (a i)).2

def joint (C : Fin k → Path v h → ℚ) (s : Rows m k v h → Equiv.Perm (Fin m))
    (t : Fin k) (x : Path v h) : ℚ :=
  ∑ r : Rows m k v h, ∑ i : Fin m, if (r i).1 = t ∧ (r (s r i)).2 = x then
    (∏ l, C (r l).1 (r l).2) / (m:ℚ) else 0

def Guarantee : Prop :=
  ∀ {m k v h : ℕ} (T : Fin k → Tree v), (∀ i, ValidTree h (T i)) →
    ∀ (p : List (Fin v) → Distribution v) (q : Distribution k)
      (C : Fin k → Path v h → ℚ), LosslessCoupling p q C →
    ∀ (ε : ℚ), 0 < ε → 0 < m → ((v:ℚ)^h)*(h+1:ℚ)^2 ≤ 2*m*ε^2 →
    (∃ s : Rows m k v h → Equiv.Perm (Fin m), ∀ r a, score T r a ≤ score T r (s r)) ∧
    ∀ s : Rows m k v h → Equiv.Perm (Fin m), (∀ r a, score T r a ≤ score T r (s r)) →
      expectedAcceptedLength T C ≤ expectedAcceptedLength T (joint C s) ∧
      NearOptimalGlobalCoupling T p q ε (joint C s)
end TreeContract
