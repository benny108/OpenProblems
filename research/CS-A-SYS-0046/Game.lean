import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Dispatch
open Finset
structure Model (S A : Type) where
  legal : S → Finset A
  live : ∀ s, (legal s).Nonempty
  obs : S → A → Finset S
  possible : ∀ s a, (obs s a).Nonempty
  ratio : S → ℚ

variable {S A : Type}

def value (m : Model S A) : ℕ → S → ℚ
  | 0, s => m.ratio s
  | n+1, s => (m.legal s).inf' (m.live s) fun a =>
      (m.obs s a).sup' (m.possible s a) (value m n)

def valid (m : Model S A) (π : ℕ → S → A) :=
  ∀ n s, π n s ∈ m.legal s

def risk (m : Model S A) (π : ℕ → S → A) : ℕ → S → ℚ
  | 0, s => m.ratio s
  | n+1, s => (m.obs s (π n s)).sup' (m.possible s _) (risk m π n)

theorem optimum (m : Model S A) :
    ∃ π, valid m π ∧ (∀ n s, risk m π n s = value m n s) ∧
      ∀ σ, valid m σ → ∀ n s, value m n s ≤ risk m σ n s := by
  classical
  have best : ∀ n s, ∃ a ∈ m.legal s, value m (n+1) s =
      (m.obs s a).sup' (m.possible s a) (value m n) := by
    intro n s
    rw [value]
    exact Finset.exists_mem_eq_inf' (m.live s) _
  let π := fun n s => Classical.choose (best n s)
  refine ⟨π, fun n s => (Classical.choose_spec (best n s)).1, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro s
      rw [risk,funext ih]
      exact (Classical.choose_spec (best n s)).2.symm
  · intro σ hs n
    induction n with
    | zero => exact fun _ => le_rfl
    | succ n ih =>
      intro s
      rw [value,risk]
      refine le_trans (Finset.inf'_le _ (hs n s)) ?_
      exact Finset.sup'_le _ _ fun t ht =>
        (ih t).trans (Finset.le_sup' (risk m σ n) ht)
end Dispatch
#print axioms Dispatch.optimum
