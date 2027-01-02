import Bank378
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Robust
open Finset
variable {X J K H : Type} [Fintype X] [DecidableEq X] [Fintype J] [Fintype K] [Fintype H]

theorem rounded (a d b r : ℝ) (hd : 0 < d) (hb : 0 < b)
    (near : |d-b| ≤ r*b) : |a/b-a/d| ≤ r*|a/d| := by
  rw [show a/b-a/d = (d-b)*(a/d)/b by field_simp, abs_div, abs_mul, abs_of_pos hb]
  apply (div_le_iff₀ hb).mpr
  calc
    _ ≤ r*b*|a/d| := mul_le_mul_of_nonneg_right near (abs_nonneg _)
    _ = _ := by ring

def num (F : X → J → ℝ) (w : K → J → ℝ) (x : X) (i : K) := ∑ j, F x j * w i j

theorem count (F : X → J → ℝ) (B : H → X → ℝ) (pos : ∀ h x, 0 < B h x)
    (r : ℝ) (fit : ∀ u : Finset X, ∃ (d : K → X → ℝ) (w : K → J → ℝ),
      (∀ i x, 0 < d i x) ∧ (∀ i, ∃ h, ∀ x, |d i x-B h x| ≤ r*B h x) ∧
      ∀ x, let a := fun i => num F w x i / d i x
           (x ∈ u ↔ ∑ i, a i < 0) ∧ r*(∑ i, |a i|) < |∑ i, a i|) :
    2^(Fintype.card X) ≤ (Fintype.card H)^(Fintype.card K) *
      ∑ j ∈ Iic (Fintype.card K * Fintype.card J), (Fintype.card X).choose j := by
  classical
  let G := fun (h : K → H) (x : X) (z : K × J) => F x z.2 / B (h z.1) x
  suffices fit' : ∀ u : Finset X, ∃ h : K → H, ∃ v : K × J → ℝ,
      ∀ x, x ∈ u ↔ ∑ z, G h x z * v z < 0 by
    simpa [Fintype.card_fun] using Bank.bank G fit'
  intro u
  obtain ⟨d,w,hd,near,sign⟩ := fit u
  choose h hh using near
  refine ⟨h,fun z => w z.1 z.2,fun x => ?_⟩
  let a := fun i => num F w x i / d i x
  let b := fun i => num F w x i / B (h i) x
  have diff : |(∑ i, b i) - ∑ i, a i| < |∑ i, a i| := by
    rw [← sum_sub_distrib]
    apply lt_of_le_of_lt _ (sign x).2
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      rounded _ _ _ _ (hd i x) (pos _ _) (hh i x))
  have eq : (∑ z : K × J, G h x z * w z.1 z.2) = ∑ i, b i := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    unfold b num
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun j _ => by unfold G; ring
  rw [eq,(sign x).1]
  change (∑ i, a i) < 0 ↔ _
  rcases le_total 0 (∑ i, a i) with p|p
  · rw [abs_of_nonneg p,abs_lt] at diff
    constructor <;> intro <;> linarith
  · rw [abs_of_nonpos p,abs_lt] at diff
    constructor <;> intro <;> linarith
end Robust
#print axioms Robust.count
