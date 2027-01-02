import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0045.
namespace Hub
variable {V : Type}
def rank (d : V → ℕ) (a b : V) : ℤ :=
  if d b < d a then -(d a : ℤ) else (d b : ℤ)
def radial (d : V → ℕ) (a b c : V) :=
  (d a = d b + 1 ∨ d b = d a + 1) ∧
  (d b = d c + 1 ∨ d c = d b + 1) ∧
  (d a = d b + 1 ∨ d c = d b + 1)

theorem turn (d : V → ℕ) (a b c : V) (h : radial d a b c) :
    rank d a b < rank d b c := by
  unfold radial at h
  unfold rank
  split <;> split <;> omega

inductive Reach {H : Type} (d : H → V → ℕ) : H × V × V → H × V × V → Prop
| one {h a b c} (step : radial (d h) a b c) : Reach d (h,a,b) (h,b,c)
| more {u v w} (p : Reach d u v) (q : Reach d v w) : Reach d u w

theorem acyclic {H : Type} (d : H → V → ℕ) (u : H × V × V) :
    ¬ Reach d u u := by
  let order := fun t : H × V × V => rank (d t.1) t.2.1 t.2.2
  have rise : ∀ {x y}, Reach d x y → order x < order y := by
    intro x y e
    induction e with
    | one h => exact turn _ _ _ _ h
    | more _ _ a b => exact Int.lt_trans a b
  intro h
  exact (Int.lt_irrefl _ (rise h))

-- Reflect westbound routes first, so horizontal steps always increase x.
def gridRank (n x y dy : ℤ) :=
  (n+1)*x + (if dy = 0 then n else if 0 < dy then y else n-1-y)

theorem gridTurn (n x y a b : ℤ) (_lo : 0 ≤ y) (hi : y < n)
    (lo' : 0 ≤ y+a) (hi' : y+a < n)
    (_first : a = -1 ∨ a = 0 ∨ a = 1)
    (_second : b = -1 ∨ b = 0 ∨ b = 1)
    (ok : a = 0 ∨ b = 0 ∨ a = b) :
    gridRank n x y a < gridRank n (if a = 0 then x+1 else x) (y+a) b := by
  unfold gridRank
  by_cases e : a = 0
  · rw [ite_eq_left e,ite_eq_left e,Int.mul_add,Int.mul_one]
    split <;> (try split) <;> omega
  · rw [ite_eq_right e,ite_eq_right e]
    split <;> split <;> (try split) <;> omega
end Hub
#print axioms Hub.acyclic
#print axioms Hub.gridTurn
