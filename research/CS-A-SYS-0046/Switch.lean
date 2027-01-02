import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Basic

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Switch

-- One full-prefix copy costs m positive ticks. Each observed step reveals
-- the additional remote ticks that could be avoided with a local copy.
def online (m paid : ℕ) : List ℕ → ℕ
  | [] => paid
  | x :: xs => if paid+x < m then online m (paid+x) xs else paid+m

theorem interval (m paid : ℕ) (xs : List ℕ) (hp : paid < m) :
    if paid + xs.sum < m then online m paid xs = paid + xs.sum
    else m ≤ online m paid xs ∧ online m paid xs ≤ 2*m-1 := by
  induction xs generalizing paid with
  | nil => simp [online,hp]
  | cons x xs ih =>
    rw [List.sum_cons, ← Nat.add_assoc, online]
    by_cases h : paid+x < m
    · rw [ite_eq_left h]
      exact ih _ h
    · rw [ite_eq_right h, ite_eq_right (show ¬ paid+x+xs.sum < m by omega)]
      omega

theorem competitive (m : ℕ) (xs : List ℕ) (hm : 0 < m) :
    m * online m 0 xs ≤ (2*m-1) * min m xs.sum := by
  have h := interval m 0 xs hm
  rw [Nat.zero_add] at h
  split at h
  · rename_i small
    rw [h,min_eq_right small.le]
    exact Nat.mul_le_mul_right _ (by omega)
  · rename_i big
    rw [min_eq_left (le_of_not_gt big),Nat.mul_comm m]
    exact Nat.mul_le_mul_right _ h.2

-- On identical unit requests, the first purchase after j rentals exposes
-- a stopping time j+1. If no purchase occurs, stop after 2*m-1 rentals.
theorem obstruction (m j : ℕ) (hm : 0 < m) :
    (2*m-1) * min m (j+1) ≤ m * (j+m) := by
  by_cases h : m ≤ j+1
  · rw [min_eq_left h,Nat.mul_comm m]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [min_eq_right (by omega : j+1 ≤ m)]
    have aux := Nat.mul_le_mul_left (m-1) (show j+1 ≤ m by omega)
    have a : 1+(m-1)=m := by omega
    have b : 2*m-1 = m+(m-1) := by omega
    rw [b, Nat.add_mul]
    calc
      _ ≤ m*(j+1)+(m-1)*m := Nat.add_le_add_left aux _
      _ = m*(j+m) := by rw [Nat.mul_comm (m-1), ← Nat.mul_add, Nat.add_assoc,a]

theorem neverBuy (m : ℕ) (hm : 0 < m) :
    (2*m-1) * min m (2*m-1) = m*(2*m-1) := by
  rw [min_eq_left (by omega : m ≤ 2*m-1),Nat.mul_comm]

end Switch
#print axioms Switch.competitive
#print axioms Switch.obstruction
