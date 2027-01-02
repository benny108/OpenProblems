import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Mixture
open Finset
variable {I : Type}

def tests (s : Finset I) (r g : I → ℚ) (e u : ℚ) :=
  (∀ i ∈ s, r i ≤ e → g i ≤ u) ∧
  (∀ i ∈ s, ∀ j ∈ s, r i < e → e < r j →
    (r j-e)*(g i-u)+(e-r i)*(g j-u) ≤ 0)

theorem support (s : Finset I) (r g : I → ℚ) (e u : ℚ)
    (ok : tests s r g e u) :
    ∃ t : ℚ, 0 ≤ t ∧ ∀ i ∈ s, g i-u ≤ t*(r i-e) := by
  classical
  let high := s.filter fun j => e < r j
  let rate := fun j => (g j-u)/(r j-e)
  let prices := insert (0 : ℚ) (high.image rate)
  have hn : prices.Nonempty := ⟨0,mem_insert_self ..⟩
  let t := prices.max' hn
  have ht : 0 ≤ t := le_max' prices 0 (mem_insert_self ..)
  refine ⟨t,ht,?_⟩
  intro i hi
  rcases lt_trichotomy (r i) e with h|h|h
  · have hm : t ∈ prices := max'_mem _ _
    rcases mem_insert.mp hm with z|p
    · rw [z,zero_mul]
      exact sub_nonpos.mpr (ok.1 i hi h.le)
    obtain ⟨j,hj,hjt⟩ := mem_image.mp p
    obtain ⟨js,gt⟩ := mem_filter.mp hj
    have b : rate j * (r j-e) = g j-u :=
      div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr gt))
    rw [hjt] at b
    apply le_of_mul_le_mul_right _ (sub_pos.mpr gt)
    have k := ok.2 i hi j js h gt
    rw [← b] at k
    linarith
  · rw [h,sub_self,mul_zero]
    exact sub_nonpos.mpr (ok.1 i hi h.le)
  · exact (div_le_iff₀ (sub_pos.mpr h)).mp
      (show rate i ≤ t from le_max' prices _ (mem_insert_of_mem
        (mem_image_of_mem rate (mem_filter.mpr ⟨hi,h⟩))))

theorem upper (s : Finset I) (r g : I → ℚ) (e u : ℚ)
    (ok : tests s r g e u) (w : I → ℚ) (pos : ∀ i ∈ s, 0 ≤ w i)
    (mass : ∑ i ∈ s, w i = 1) (budget : ∑ i ∈ s, w i*r i ≤ e) :
    ∑ i ∈ s, w i*g i ≤ u := by
  obtain ⟨t,ht,h⟩ := support s r g e u ok
  have bound : ∑ i ∈ s, (w i*g i-w i*u) ≤
      ∑ i ∈ s, t*(w i*r i-w i*e) := by
    apply sum_le_sum
    intro i hi
    linarith [mul_le_mul_of_nonneg_left (h i hi) (pos i hi)]
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,mass] at bound
  linarith [mul_le_mul_of_nonneg_left budget ht]
end Mixture
#print axioms Mixture.upper
