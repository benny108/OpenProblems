import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Edge
open Finset
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X]

def degree (a b : I → X) (y : X) : ℕ :=
  ∑ i, ((if a i = y then 1 else 0) + (if b i = y then 1 else 0))

theorem regular (a b : I → X) (χ : X → X → ℝ) (zero : X)
    (triv : ∀ x, χ zero x = 1)
    (orth : ∀ x y, ∑ s, χ s x * χ s y = if x=y then (Fintype.card X : ℝ) else 0)
    (mean : ∀ s, s ≠ zero → ∑ x, χ s x = 0)
    (g : I → X → ℝ) (coeff : X → ℝ) (nz : ∀ s, s ≠ zero → coeff s ≠ 0)
    (transfer : ∀ i s, s ≠ zero →
      ∑ x, χ s x * g i x = coeff s * (χ s (a i) + χ s (b i)))
    (c : ℝ) (flat : ∀ x, ∑ i, g i x = c) (y : X) :
    Fintype.card X * degree a b y = 2 * Fintype.card I := by
  have vanish (s : X) (hs : s ≠ zero) : ∑ i, (χ s (a i) + χ s (b i)) = 0 := by
    apply (mul_eq_zero.mp (show coeff s * (∑ i, (χ s (a i) + χ s (b i))) = 0 from ?_)).resolve_left (nz s hs)
    rw [mul_sum]
    simp_rw [← transfer _ s hs]
    rw [sum_comm]
    simp_rw [← mul_sum,flat,← sum_mul,mean s hs,zero_mul]
  have e : ∑ s, (∑ i, (χ s (a i) + χ s (b i))) * χ s y = 2 * (Fintype.card I : ℝ) := by
    rw [sum_eq_single zero]
    · simp [triv];ring
    · intro s _ hs
      rw [vanish s hs,zero_mul]
    · simp
  simp_rw [sum_mul,add_mul] at e
  rw [sum_comm] at e
  simp_rw [sum_add_distrib,orth] at e
  have h : (Fintype.card X : ℝ) * (degree a b y : ℝ) = 2 * (Fintype.card I : ℝ) := by
    rw [← e]
    simp [degree, sum_add_distrib, mul_add, ← sum_filter, mul_comm]
  exact_mod_cast h

theorem multiples {n k : ℕ} (d : ℕ) (eq : 2^(n+1)*d = 2*k) : 2^n ∣ k := by
  refine ⟨d,?_⟩
  rw [pow_succ] at eq
  nlinarith
end Edge
#print axioms Edge.regular
#print axioms Edge.multiples
