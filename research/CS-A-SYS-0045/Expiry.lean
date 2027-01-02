import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Expiry

-- z is residual think time. Wait on ties. d is the waiting job's work,
-- c the returning job's last turn and r the cost of restoring its prefix.
def finish (d c r t z : ℕ) :=
  if z ≤ t then z+c+d else max z (t+d)+r+c

theorem monotone (d c r t x y : ℕ) (h : x ≤ y) :
    finish d c r t x ≤ finish d c r t y := by
  unfold finish
  split <;> split <;> omega

-- F is an integer-valued delay CDF evaluated in rational probability.
-- A monotone image crosses the target at exactly the image of its quantile.
def rank (p : ℚ) (F : ℕ → ℚ) (q : ℕ) :=
  ∀ z, p ≤ F z ↔ q ≤ z

theorem quantile (d c r t q : ℕ) (F : ℕ → ℚ) (p : ℚ) (hq : rank p F q)
    (deadline : ℕ) :
    (∃ z, p ≤ F z ∧ finish d c r t z ≤ deadline) ↔
    finish d c r t q ≤ deadline := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact (monotone d c r t q z ((hq z).mp hz)).trans h
  · exact fun h => ⟨q,(hq q).mpr le_rfl,h⟩

def choice (d r a q : ℕ) :=
  if a < q ∧ max q (a+d)+r < q+d then a else max a q

theorem optimal (d c r a q : ℕ) :
    a ≤ choice d r a q ∧
    finish d c r (choice d r a q) q = min (q+c+d) (max q (a+d)+r+c) ∧
    ∀ t, a ≤ t → finish d c r (choice d r a q) q ≤ finish d c r t q := by
  unfold finish choice
  split <;> constructor
  all_goals try omega
  all_goals
    constructor
    · split <;> omega
    · intro t ht
      split <;> split <;> omega
end Expiry
#print axioms Expiry.optimal
