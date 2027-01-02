import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace PairTrap
open Finset

-- Starts in actual dispatch order, with positive service before the pause.
def separated (D : ℕ) (starts : List ℕ) :=
  starts.Pairwise (fun t u => t+1+D ≤ u)

theorem elapsed (D T : ℕ) (starts : List ℕ)
    (gap : separated D starts) (done : ∀ t ∈ starts, t+1+D ≤ T) :
    starts.length*(D+1) ≤ T := by
  suffices ∀ a : ℕ, a ≤ T → (∀ t ∈ starts, a ≤ t) → a+starts.length*(D+1) ≤ T by
    simpa using this 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  induction starts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨h,tail⟩ := List.pairwise_cons.mp gap
    intro a _ lo
    have b := ih tail (fun u hu => done u (by simp [hu])) (t+1+D) (done t (by simp)) h
    have c := lo t (by simp)
    rw [List.length_cons,Nat.add_mul,one_mul]
    omega

theorem collision (B : ℕ) :
    ¬ (B+1 ≤ B ∨ 1+B ≤ B) := by omega

-- For each fixed random tape either the baseline is slow, or a pair world
-- pays at least C. Summing over worlds avoids an adaptive adversary.
theorem charge {I : Type} (pairs : Finset I) (base C L : ℚ) (cost : I → ℚ)
    (hb : 0 ≤ base) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hp : ∀ i ∈ pairs, 0 ≤ cost i)
    (dichotomy : L ≤ base ∨ ∃ i ∈ pairs, C ≤ cost i) :
    C*L ≤ C*base + L*(∑ i ∈ pairs, cost i) := by
  rcases dichotomy with h|⟨i,hi,h⟩
  · exact (mul_le_mul_of_nonneg_left h hc).trans
      (le_add_of_nonneg_right (mul_nonneg hl (sum_nonneg hp)))
  · have b := h.trans (single_le_sum hp hi)
    linarith [mul_nonneg hc hb,mul_le_mul_of_nonneg_left b hl]

theorem lower {I : Type} (pairs : Finset I) (base C L U V r : ℚ) (cost : I → ℚ)
    (hc : 0 ≤ C) (hl : 0 ≤ L)
    (energy : C*L ≤ C*base + L*(∑ i ∈ pairs, cost i))
    (large : r*(C*U+L*(pairs.card*(V:ℚ))) < C*L) :
    r*U < base ∨ ∃ i ∈ pairs, r*V < cost i := by
  by_contra! bad
  have b : (∑ i ∈ pairs, cost i) ≤ pairs.card*(r*V) := by
    simpa using sum_le_sum (s:=pairs) (fun i hi => bad.2 i hi)
  linarith [mul_le_mul_of_nonneg_left bad.1 hc,mul_le_mul_of_nonneg_left b hl]

theorem choose (N K r : ℚ) (V : ℕ → ℚ) (hr : r < N) :
    ∃ D C : ℕ, 0 < D ∧ 0 < C ∧
      r*((C:ℚ)*(D+2*N)+(N*D)*(K*V D)) < C*(N*D) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max 0 (2*r*N/(N-r)))
  have a := (div_lt_iff₀ (sub_pos.mpr hr)).mp (lt_of_le_of_lt (le_max_right _ _) hd)
  have pos : 0 < N*d-r*(d+2*N) := by linarith
  obtain ⟨c,hc⟩ := exists_nat_gt (max 0 (r*(N*d)*(K*V d)/(N*d-r*(d+2*N))))
  have b := (div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) hc)
  refine ⟨d,c,?_,?_,by linarith⟩
  · exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hd)
  · exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hc)
theorem average {I J : Type} (pairs : Finset I) (tapes : Finset J)
    (C L : ℚ) (p base : J → ℚ) (cost : J → I → ℚ)
    (prob : ∀ j ∈ tapes, 0 ≤ p j) (mass : ∑ j ∈ tapes, p j = 1)
    (path : ∀ j ∈ tapes, C*L ≤ C*base j + L*∑ i ∈ pairs, cost j i) :
    C*L ≤ C*(∑ j ∈ tapes, p j*base j) +
      L*(∑ i ∈ pairs, ∑ j ∈ tapes, p j*cost j i) := by
  calc
    C*L = ∑ j ∈ tapes, p j*(C*L) := by rw [← sum_mul,mass,one_mul]
    _ ≤ ∑ j ∈ tapes, p j*(C*base j + L*∑ i ∈ pairs, cost j i) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (path j hj) (prob j hj)
    _ = _ := by
      rw [sum_comm (s:=pairs) (t:=tapes),mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [← mul_sum]
      ring

theorem exampleGap :
    (2:ℚ)*(6000*21 + 45*(3*57)) < 6000*45 := by norm_num
end PairTrap
#print axioms PairTrap.lower
#print axioms PairTrap.average
#print axioms PairTrap.choose
