import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
-- CS-A-ARCH-0045. Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Panel
open Finset
variable {E : Type} [Fintype E]
theorem cut (flow cap : E → ℚ) (d r : ℚ) (hr : 0 ≤ r)
    (cross : d ≤ ∑ i, flow i) (fit : ∀ i, flow i*r ≤ cap i) :
    d*r ≤ ∑ i, cap i := by
  calc
    _ ≤ (∑ i, flow i)*r := mul_le_mul_of_nonneg_right cross hr
    _ = ∑ i, flow i*r := Finset.sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun i _ => fit i

def rate (b h : ℚ) := min (b/1024) h

theorem mesh (b h : ℚ) (hb : 0 ≤ b) (hh : 0 ≤ h) (ub : b ≤ 1) :
    (0 ≤ rate b h ∧ rate b h ≤ h ∧ 1024*rate b h ≤ b ∧ 1024*rate b h ≤ 1) ∧
    ∀ (load : Fin 16 → ℚ) (r : ℚ), 0 ≤ r → r ≤ h →
      16384 ≤ ∑ i, load i → (∀ i, load i*r ≤ b) → r ≤ rate b h := by
  constructor
  · unfold rate
    have l := min_le_left (b/1024) h
    exact ⟨le_min (by linarith) hh,min_le_right _ _,by linarith,by linarith⟩
  intro load r hr th demand fit
  have g := cut load (fun _ => b) 16384 r hr demand fit
  have eq : (∑ _ : Fin 16, b) = 16*b := by simp
  rw [eq] at g
  exact le_min (by linarith) th

theorem reduction (b h r : ℚ) (ub : 16*b ≤ 1)
    :
    (r ≤ h ∧ r/16 ≤ b ∧ r ≤ 1) ↔ r ≤ min (16*b) h := by
  rw [le_min_iff]
  constructor
  · rintro ⟨l,g,_⟩
    exact ⟨by linarith,l⟩
  rintro ⟨l,g⟩
  exact ⟨g,by linarith,by linarith⟩
end Panel
#print axioms Panel.mesh
#print axioms Panel.reduction
