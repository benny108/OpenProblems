import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0051. Two proxies with dependent errors.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051
open Finset
def bit (i : Bool) : ℝ := if i then 1 else -1
def errors (a z : ℝ) (i j : Bool) :=
  (1 + bit i*a + bit j*a + bit i*bit j*z)/4
def flipIf (u i : Bool) := if u then i else !i
def triple (t a z : ℝ) (i j k : Bool) :=
  ∑ u : Bool, (1+bit (flipIf u i)*t)/2 * errors a z (flipIf u j) (flipIf u k)/2
theorem obs (t a z : ℝ) (i j k : Bool) : triple t a z i j k =
    (1+(bit i*bit j+bit i*bit k)*(t*a)+bit j*bit k*z)/8 := by
  cases i <;> cases j <;> cases k <;> simp [triple,bit,errors,flipIf] <;> ring
theorem cells (a z : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1/4) (hz : 0 ≤ z) (hz' : z ≤ 1/16) :
    (∀ i j, 0 ≤ errors a z i j) ∧ (∑ i, ∑ j, errors a z i j) = 1 ∧
    (∑ i, ∑ j, bit i*errors a z i j) = a ∧
    (∑ i, ∑ j, bit j*errors a z i j) = a ∧
    (∑ i, ∑ j, bit i*bit j*errors a z i j) = z := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [errors,bit] <;> linarith
  all_goals (simp [errors,bit]; ring)
theorem witness (l t h ρ : ℝ) (hl : 0 < l) (hu : l ≤ 1/8)
    (ht : 0 < t) (hh : 0 < h) (hs : h ≤ t)
    (hr : 8*l^2*h ≤ ρ*t) :
    ∃ b, l ≤ b ∧ b ≤ 2*l ∧ 0 < (2*l)^2-b^2 ∧ (2*l)^2-b^2 ≤ ρ ∧
      triple t (2*l) ((2*l)^2) = triple (t+h) b ((2*l)^2) := by
  let b := 2*l*t/(t+h)
  have e : (t+h)*b = t*(2*l) := by
    unfold b
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  have lo : l ≤ b := (le_div_iff₀ (by positivity : 0 < t+h)).mpr (by nlinarith)
  have hi : b < 2*l := (div_lt_iff₀ (by positivity : 0 < t+h)).mpr (by nlinarith)
  refine ⟨b,lo,hi.le,by nlinarith,?_,?_⟩
  · apply le_of_mul_le_mul_left _ ht
    have f : t*(2*l-b) = h*b := by linarith
    calc
      t*((2*l)^2-b^2) = t*(2*l-b)*(2*l+b) := by ring
      _ = h*b*(2*l+b) := by rw [f]
      _ ≤ h*(2*l)*(4*l) := mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
      _ ≤ t*ρ := by linarith
  · funext i j k
    rw [obs,obs,e]

abbrev Record := Bool × Bool × Bool
def sampleMass (n : ℕ) (t a z : ℝ) (r : Fin n → Record) :=
  ∏ i, triple t a z (r i).1 (r i).2.1 (r i).2.2

theorem indistinguishable (l t h ρ : ℝ) (hl : 0 < l) (hu : l ≤ 1/8)
    (ht : 0 < t) (hh : 0 < h) (hs : h ≤ t) (hcap : t+h ≤ 1/2)
    (hr : 8*l^2*h ≤ ρ*t) :
    ∃ b, l ≤ b ∧ b ≤ 2*l ∧ 0 < (2*l)^2-b^2 ∧ (2*l)^2-b^2 ≤ ρ ∧
      (1+t)/(1-t) < (1+(t+h))/(1-(t+h)) ∧
      ∀ n, sampleMass n t (2*l) ((2*l)^2) = sampleMass n (t+h) b ((2*l)^2) := by
  obtain ⟨b,lo,hi,hp,hr',e⟩ := witness l t h ρ hl hu ht hh hs hr
  refine ⟨b,lo,hi,hp,hr',?_,?_⟩
  · apply (div_lt_div_iff₀ (by linarith : 0 < 1-t) (by linarith : 0 < 1-(t+h))).mpr
    linarith
  · intro n
    funext r
    unfold sampleMass
    rw [e]
#print axioms indistinguishable
#print axioms cells
end Boundless.Curated.CS_H_CI_0051
