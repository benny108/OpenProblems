import Fixed377
namespace FixedFeatures
theorem optimalCount (n k : ℕ) (hn : 0 < n)
    (F : (Fin n → Bool) → Option (Fin k × Fin n) → ℝ)
    (h : ∀ f : (Fin n → Bool) → Bool, ∃ w : Option (Fin k × Fin n) → ℝ,
      ∀ x, f x = true ↔ ∑ j, F x j * w j < 0) :
    (2^n + n - 2) / n ≤ k := by
  have b := heads n k F h
  have p : 0 < 2^n := by positivity
  have hh : 2^n + n - 2 < (k+1)*n := by rw [Nat.add_mul,one_mul]; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr hh)
#print axioms optimalCount
end FixedFeatures
