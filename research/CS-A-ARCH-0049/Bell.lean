import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0049.
namespace Bell
open Finset
variable {S A : Type} [Fintype S]
structure Model (S A : Type) where
  legal : S → A → Prop
  price : S → A → ℚ
  prob : S → A → S → ℚ
  nonneg : ∀ s a t, 0 ≤ prob s a t
  rank : S → ℕ
  next : ∀ s a t, 0 < prob s a t → rank t < rank s

def step (m : Model S A) (v : S → ℚ) (s : S) (a : A) :=
  m.price s a + ∑ t, m.prob s a t * v t

theorem optimal (m : Model S A) (v w : S → ℚ)
    (lower : ∀ s a, m.legal s a → v s ≤ step m v s a)
    (policy : ∀ s, ∃ a, m.legal s a ∧ w s = step m w s a) :
    ∀ s, v s ≤ w s := by
  suffices ∀ n : ℕ, ∀ s, m.rank s < n → v s ≤ w s from
    fun s => this (m.rank s+1) s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro s h; exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro s h
    obtain ⟨a,ok,e⟩ := policy s
    rw [e]
    apply (lower s a ok).trans
    unfold step
    apply add_le_add le_rfl
    apply sum_le_sum
    intro t _
    rcases (m.nonneg s a t).eq_or_lt with z|pos
    · rw [← z,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (ih t (lt_of_lt_of_le (m.next s a t pos)
      (Nat.le_of_lt_succ h))) pos.le
end Bell
#print axioms Bell.optimal
