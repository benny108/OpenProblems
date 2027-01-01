import Reuse362
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Reuse
variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq R]
theorem discarded (f : I → Tree R) (keep : R → Prop) [DecidablePred keep]
    (extra : R → ℕ) (bound : ∀ r, ¬keep r → ∑ i, uses r (f i) ≤ 1 + extra r) :
    ∑ i, tiles keep (f i) ≤ Fintype.card I +
      ∑ r ∈ Finset.univ.filter (fun r => ¬keep r), (1 + extra r) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cut keep (f i))
  rw [Finset.sum_add_distrib,Finset.sum_comm] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro r _
  by_cases a : keep r
  · simp [a]
  · simpa [a] using bound r a

theorem certificate (f : I → Tree R) (keep : R → Prop) [DecidablePred keep]
    (extra : R → ℕ) (bound : ∀ r, ¬keep r → ∑ i, uses r (f i) ≤ 1 + extra r)
    (n k j v e : ℕ)
    (budget : (Finset.univ.filter (fun r => ¬keep r)).card + j ≤ k)
    (surplus : ∑ r ∈ Finset.univ.filter (fun r => ¬keep r), extra r ≤ e)
    (frontier : n ≤ (∑ i, tiles keep (f i)) + v) :
    n - Fintype.card I ≤ v + (k-j) + e := by
  have h := discarded f keep extra bound
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at h
  omega
#print axioms Reuse.certificate
