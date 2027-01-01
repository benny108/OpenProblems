import Mathlib.Analysis.Real.Sqrt
namespace BoundaryProfile
theorem price (d f c r t : ℕ) (hf : d ≤ f) (hc : d ≤ r*c) :
    d ≤ r*t + ((c-t)+(f-c-t)) := by
  by_cases h : r = 0
  · subst r
    simp at hc
    omega
  by_cases j : r = 1
  · subst r
    simp at hc
    omega
  have := Nat.mul_le_mul_right t (show 2 ≤ r by omega)
  omega

theorem total {P : Type} [Fintype P] (d f c r : P → ℕ) (k t : ℕ)
    (hf : ∀ i, d i ≤ f i) (hc : ∀ i, d i ≤ r i*c i) (hk : ∑ i, r i ≤ k) :
    ∑ i, d i ≤ k*t + ∑ i, ((c i-t)+(f i-c i-t)) := by
  calc
    _ ≤ ∑ i, (r i*t + ((c i-t)+(f i-c i-t))) :=
      Finset.sum_le_sum fun i _ => price _ _ _ _ _ (hf i) (hc i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right t hk) _

theorem guarantee (opt U k g b A : ℕ) (bound : opt ≤ U) (eligible : 5*U ≤ 10*k+6*b)
    (budget : g ≤ k) (maximal : g<k → opt ≤ k+6*g+3*b)
    (value : k+g+b ≤ A ∨ opt ≤ A) : 7*opt ≤ 12*A := by
  by_cases h : g<k
  · have := maximal h
    omega
  · omega
#print axioms total
#print axioms guarantee
end BoundaryProfile
