import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Peak
open Finset
variable {I X : Type} [Fintype I] [Fintype X]

-- F is the reciprocal parity sum. A and B are the zero and one slices,
-- both oriented by parity of the remaining coordinates.
theorem envelope (q v F M : ℝ) (b w u z A B : I → ℝ)
    (hq : 0 ≤ q) (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i)
    (norm : q + ∑ i, b i = 1)
    (pf : 0 ≤ F) (pa : ∀ i, 0 ≤ A i) (pb : ∀ i, 0 ≤ B i)
    (fm : F ≤ M) (am : ∀ i, A i ≤ M)
    (bal : q*F + ∑ i, (b i*A i - (b i+w i)*B i) = 0)
    (hv : |v| ≤ 1) (hu : ∀ i, |u i| ≤ 1) (hz : ∀ i, |z i| ≤ 1) :
    |q*F*v + ∑ i, (b i*A i*u i - (b i+w i)*B i*z i)| ≤ 2*M := by
  have aux (a x : ℝ) (h : 0 ≤ a) (g : |x| ≤ 1) : |a*x| ≤ a := by
    rw [abs_mul,abs_of_nonneg h]
    exact mul_le_of_le_one_right h g
  have p : q*F + ∑ i, b i*A i ≤ M := by
    calc
      _ ≤ q*M + ∑ i, b i*M := add_le_add (mul_le_mul_of_nonneg_left fm hq)
        (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (am i) (hb i))
      _ = M := by rw [← sum_mul,← add_mul,norm,one_mul]
  apply (abs_add_le _ _).trans
  apply (add_le_add (aux _ _ (mul_nonneg hq pf) hv) (abs_sum_le_sum_abs _ _)).trans
  have s := sum_le_sum (s:=univ) fun i _ =>
    (abs_sub _ _).trans (add_le_add (aux _ _ (mul_nonneg (hb i) (pa i)) (hu i))
      (aux _ _ (mul_nonneg (add_nonneg (hb i) (hw i)) (pb i)) (hz i)))
  rw [sum_sub_distrib] at bal
  rw [sum_add_distrib] at s
  linarith

theorem aggregate (χ : X → ℝ) (h : I → X → ℝ) (M γ : ℝ)
    (corr : ∀ i, |∑ x, χ x*h i x| ≤ 2*M)
    (margin : ∀ x, γ ≤ χ x*(∑ i, h i x)) :
    (Fintype.card X : ℝ)*γ ≤ Fintype.card I*(2*M) := by
  have s := sum_le_sum (s:=univ) fun x _ => margin x
  simp_rw [mul_sum] at s
  rw [sum_comm, sum_const, card_univ, nsmul_eq_mul] at s
  exact s.trans (by simpa using sum_le_sum (s:=univ) fun i _ =>
    (le_abs_self _).trans (corr i))

theorem orbit (χ f : X → ℝ) (e : X → X ≃ X)
    (law : ∀ x y, χ x*χ y = χ (e x y)) (a : ℝ) (x : X) :
    χ x * (∑ y, a*χ y*f (e x y)) = a * ∑ y, χ y*f y := by
  rw [← Equiv.sum_comp (e x) (fun y => χ y*f y),mul_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← law]
  ring
end Peak
#print axioms Peak.envelope
#print axioms Peak.aggregate
#print axioms Peak.orbit
