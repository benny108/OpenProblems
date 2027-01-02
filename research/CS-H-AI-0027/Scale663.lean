import Robust662
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Scale
open Finset

theorem truncate {I : Type} [Fintype I] (a b : I → ℝ) (t r : ℝ)
    (pos : 0 < ∑ j, b j)
    (small : (Fintype.card I : ℝ)*t ≤ r/2*(∑ j, b j))
    (lo : ∀ j, b j ≤ a j)
    (hi : ∀ j, a j ≤ (1+r/2)*b j+t) :
    0 < ∑ j, a j ∧ |(∑ j, a j)-(∑ j, b j)| ≤ r*(∑ j, b j) := by
  have lower := sum_le_sum (s := univ) (fun i _ => lo i)
  have upper := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at upper
  rw [abs_of_nonneg (sub_nonneg.mpr lower)]
  exact ⟨pos.trans_le lower, by linarith⟩

theorem quadratic {K J : Type} [Fintype K] [Fintype J]
    (w : K → J → ℝ) (x : J → ℝ) (d c z : K → ℝ) (r : ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ i, 0 < c i) (hz : ∀ i, 0 < z i)
    (approx : ∀ i, |d i - c i / z i| ≤ r*(c i / z i))
    (margin : r*(∑ i, |(∑ j, w i j*x j)/d i|) < |∑ i, (∑ j, w i j*x j)/d i|) :
    let y := ∑ i, (∑ j, w i j*x j)/d i
    let p := ∑ i, ∑ j, w i j * z i * (x j / c i)
    (y < 0 ∧ p < 0) ∨ (0 < y ∧ 0 < p) := by
  let a := fun i => ∑ j, w i j*x j
  have eq : (∑ i, ∑ j, w i j * z i * (x j / c i)) = ∑ i, a i / (c i/z i) := by
    apply sum_congr rfl
    intro i _
    unfold a
    rw [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [inv_div]
    ring
  have diff : |(∑ i, a i / (c i/z i)) - ∑ i, a i/d i| < |∑ i, a i/d i| := by
    rw [← sum_sub_distrib]
    apply lt_of_le_of_lt _ margin
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      Robust.rounded _ _ _ _ (hd i) (div_pos (hc i) (hz i)) (approx i))
  dsimp only
  rw [eq]
  change ((∑ i, a i/d i) < 0 ∧ _) ∨ (0 < (∑ i, a i/d i) ∧ _)
  rcases le_total 0 (∑ i, a i/d i) with h|h
  · rw [abs_of_nonneg h, abs_lt] at diff
    right; constructor <;> linarith
  · rw [abs_of_nonpos h, abs_lt] at diff
    left; constructor <;> linarith
end Scale
#print axioms Scale.truncate
#print axioms Scale.quadratic
