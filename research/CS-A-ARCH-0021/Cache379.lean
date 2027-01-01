import Mathlib.Analysis.Real.Sqrt
namespace CacheScale
open Finset
theorem scale {I : Type} (J : Finset I) (size : I → ℕ) (K d : ℕ)
    (hd : 0 < d) (fits : ∑ i ∈ J, size i ≤ K) :
    ∑ i ∈ J, size i / d ≤ K / d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Finset.sum_mul]
  exact le_trans (sum_le_sum fun i _ => Nat.div_mul_le_self (size i) d) fits

theorem modal {I : Type} (J : Finset I) (K d : ℕ) (hd : 0 < d) :
    (∑ _i ∈ J, d) ≤ K ↔ J.card ≤ K/d := by
  simp [Nat.le_div_iff_mul_le hd]

theorem subFour (base fixed saved bound paid opt : ℕ)
    (a : paid + fixed + saved = base)
    (b : base ≤ opt + fixed + bound)
    (c : 4*bound < 3*(base-fixed)+saved)
    (fits : fixed ≤ base) : paid < 4*opt := by omega
#print axioms scale
#print axioms modal
#print axioms subFour
end CacheScale
