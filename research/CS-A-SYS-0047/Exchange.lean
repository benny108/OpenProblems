import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Exchange

def quad (a b c x : ℚ) := a*x*x+b*x+c

theorem extreme (a b c l x u : ℚ) (pos : 0 < a) (lo : l < x) (hi : x < u) :
    quad a b c x < quad a b c l ∨ quad a b c x < quad a b c u := by
  by_contra! h
  have p := mul_pos (mul_pos (mul_pos pos (sub_pos.mpr lo)) (sub_pos.mpr hi))
    (sub_pos.mpr (lo.trans hi))
  have e := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hi.le)
  have f := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr lo.le)
  unfold quad at e f
  linarith

-- Updating Gram entries A,B,C by one feature row (D-x,x).
def determinant (A B C D x : ℚ) :=
  (A+(D-x)^2)*(C+x^2)-(B+(D-x)*x)^2

theorem improve (A B C D l x u : ℚ) (pos : 0 < A+2*B+C)
    (lo : l < x) (hi : x < u) :
    determinant A B C D x < determinant A B C D l ∨
    determinant A B C D x < determinant A B C D u := by
  have eq : ∀ y, determinant A B C D y =
      quad (A+2*B+C) (-2*D*(B+C)) (A*C+C*D^2-B^2) y := by
    intro y
    unfold determinant quad
    ring
  simp only [eq]
  exact extreme _ _ _ _ _ _ pos lo hi

theorem obstruction {I : Type} (D : Finset I) (f g pred : I → ℚ)
    (e : ℚ) (m : ℕ) (many : 2*m < D.card)
    (sep : ∀ i ∈ D, f i - g i > 2*e)
    (badF badG : Finset I)
    (okF : ∀ i ∈ D, i ∉ badF → f i - e ≤ pred i)
    (okG : ∀ i ∈ D, i ∉ badG → pred i ≤ g i + e) :
    m < badF.card ∨ m < badG.card := by
  classical
  have sub : D ⊆ badF ∪ badG := by
    intro i hi
    rw [Finset.mem_union]
    by_contra! h
    linarith [sep i hi,okF i hi h.1,okG i hi h.2]
  have b := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega
end Exchange
#print axioms Exchange.improve
#print axioms Exchange.obstruction
