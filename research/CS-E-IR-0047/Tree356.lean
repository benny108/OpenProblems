import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace SparseSearch
variable {C P : Type} [Fintype C] [Fintype P] [Nonempty P]
theorem pooled (q d node : P → C → ℝ) (s : ℝ)
    (nn : ∀ p i, 0 ≤ q p i) (dom : ∀ p i, d p i ≤ node p i)
    (upper : ∀ p, s ≤ ∑ i, q p i*d p i) :
    s ≤ Finset.univ.inf' Finset.univ_nonempty (fun p => ∑ i, q p i*node p i) := by
  apply Finset.le_inf'
  intro p _
  exact (upper p).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (dom p i) (nn p i))
def beats (s : ℝ) (i : ℕ) (t : ℝ) (j : ℕ) := t < s ∨ (s=t ∧ i<j)
theorem prune (q d node : P → C → ℝ) (s t : ℝ) (first i j : ℕ)
    (nn : ∀ p c, 0 ≤ q p c) (dom : ∀ p c, d p c ≤ node p c)
    (upper : ∀ p, s ≤ ∑ c, q p c*d p c) (idx : first ≤ i)
    (stop : ¬ beats (Finset.univ.inf' Finset.univ_nonempty
      (fun p => ∑ c, q p c*node p c)) first t j) : ¬ beats s i t j := by
  have le := pooled q d node s nn dom upper
  intro win
  apply stop
  rcases win with win|⟨eq,h⟩
  · exact Or.inl (lt_of_lt_of_le win le)
  · subst s
    rcases le.eq_or_lt with e|l
    · exact Or.inr ⟨e.symm,lt_of_le_of_lt idx h⟩
    · exact Or.inl l
#print axioms SparseSearch.prune
