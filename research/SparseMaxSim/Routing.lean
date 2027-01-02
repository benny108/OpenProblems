import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/- Bin Huang (@benny108), assisted by OpenAI Codex. -/
open Finset
noncomputable section
namespace SparseMaxSim
variable {I J Ω : Type} [Fintype I] [Fintype J] [DecidableEq J]

-- Supports supplied by a maximizing token. A bounded token is 1-Lipschitz.
lemma support_bound {V : Type} (f g : V → ℝ) (v w : V) (e : ℝ)
    (hv : ∀ u, f u ≤ f v) (hw : ∀ u, g u ≤ g w)
    (h : ∀ u, |f u - g u| ≤ e) : |f v - g w| ≤ e := by
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h w)).1,hv w],
    by linarith [(abs_le.mp (h v)).2,hw v]⟩

open scoped RealInnerProductSpace
theorem dot_error {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y v : H) (hv : ‖v‖ ≤ 1) : |⟪x,v⟫ - ⟪y,v⟫| ≤ ‖x-y‖ := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

-- 2.1. Token-indexed sums count repeated routes with multiplicity.
omit [Fintype J] in
theorem omission (s e : I → ℝ) (r : I → J) (h z : J → ℝ) (A : Finset J)
    (bound : ∀ i, |s i - h (r i)| ≤ e i) :
    abs (|(∑ i, s i) - ∑ i, (if r i ∈ A then z (r i) else 0)| -
      |∑ i, (if r i ∈ A then 0 else h (r i))|) ≤
    (∑ i, e i) + ∑ i, (if r i ∈ A then |h (r i) - z (r i)| else 0) := by
  refine le_trans (abs_abs_sub_abs_le _ _) ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  by_cases m : r i ∈ A
  · simp only [ite_eq_left m,sub_zero]
    rw [show s i - z (r i) = (s i - h (r i)) + (h (r i) - z (r i)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (bound i) le_rfl)
  · simpa [m] using bound i

-- A threshold certificate handles ties and zero weights.
lemma best (w : J → ℝ) (A C : Finset J) (b : ℝ) (bp : 0 ≤ b)
    (keep : ∀ j ∈ A, b ≤ w j) (drop : ∀ j ∉ A, w j ≤ b)
    (size : C.card ≤ A.card) :
    ∑ j ∈ Aᶜ, w j ≤ ∑ j ∈ Cᶜ, w j := by
  have k : (A \ C).card • b ≤ ∑ j ∈ A \ C, w j :=
    card_nsmul_le_sum _ _ _ (fun j hj => keep j (mem_sdiff.mp hj).1)
  have l := sum_le_card_nsmul (C \ A) w b (fun j hj => drop j (mem_sdiff.mp hj).2)
  have h1 := card_sdiff_add_card_inter A C
  have h2 := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at h2
  have hh : (C \ A).card ≤ (A \ C).card := by omega
  rw [nsmul_eq_mul] at k l
  have le := l.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) bp).trans k)
  have u := sum_sdiff (f:=w) (inter_subset_left (s₁:=A) (s₂:=C))
  have v := sum_sdiff (f:=w) (inter_subset_right (s₁:=A) (s₂:=C))
  have ea : A \ (A ∩ C) = A \ C := by ext; simp
  have ec : C \ (A ∩ C) = C \ A := by ext; simp
  rw [ea] at u
  rw [ec] at v
  linarith [sum_add_sum_compl A w, sum_add_sum_compl C w]

open MeasureTheory
variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s e : Ω → ℝ) (r : Ω → J) (h : J → ℝ)
def loss (A : Finset J) (x : Ω) := |s x - if r x ∈ A then h (r x) else 0|
def weight (j : J) := μ.real {x | r x = j} * |h j|

lemma risk_tail (A : Finset J) (mr : ∀ j, MeasurableSet {x | r x = j})
    (ie : Integrable e μ) (il : Integrable (loss s r h A) μ)
    (bound : ∀ x, |s x - h (r x)| ≤ e x) :
    |(∫ x, loss s r h A x ∂μ) - ∑ j ∈ Aᶜ, weight μ r h j| ≤ ∫ x, e x ∂μ := by
  let t (j : J) := Set.indicator {x | r x = j} (fun _ => |h j|)
  have it (j : J) (_ : j ∈ Aᶜ) : Integrable (t j) μ :=
    (integrable_const _).indicator (mr j)
  have et : (∫ x, ∑ j ∈ Aᶜ, t j x ∂μ) = ∑ j ∈ Aᶜ, weight μ r h j := by
    rw [integral_finsetSum _ it]
    apply sum_congr rfl
    intro j _
    exact (integral_indicator_const (μ:=μ) |h j| (mr j)).trans (smul_eq_mul _ _)
  have int := integrable_finsetSum _ it
  rw [← et, ← integral_sub il int]
  refine abs_integral_le_integral_abs.trans (integral_mono (il.sub int).abs ie ?_)
  intro x
  change |loss s r h A x - ∑ j ∈ Aᶜ, t j x| ≤ e x
  have ht : (∑ j ∈ Aᶜ, t j x) = if r x ∈ A then 0 else |h (r x)| := by
    by_cases a : r x ∈ A
    · rw [ite_eq_left a]
      apply sum_eq_zero
      intro j hj
      have ne : r x ≠ j := fun eq => (mem_compl.mp hj) (eq ▸ a)
      simp [t,ne]
    · rw [sum_eq_single_of_mem (r x) (mem_compl.mpr a)]
      · simp [t,a]
      · intro j _ ne
        simp [t,Ne.symm ne]
  rw [ht]
  by_cases a : r x ∈ A
  · simpa [loss,a] using bound x
  · simpa [loss,a] using
      (le_trans (abs_abs_sub_abs_le _ _) (bound x))

theorem regret (A C : Finset J) (b : ℝ) (bp : 0 ≤ b)
    (keep : ∀ j ∈ A, b ≤ weight μ r h j) (drop : ∀ j ∉ A, weight μ r h j ≤ b)
    (size : C.card ≤ A.card) (mr : ∀ j, MeasurableSet {x | r x = j})
    (ie : Integrable e μ) (ia : Integrable (loss s r h A) μ)
    (ic : Integrable (loss s r h C) μ)
    (bound : ∀ x, |s x - h (r x)| ≤ e x) :
    (∫ x, loss s r h A x ∂μ) - (∫ x, loss s r h C x ∂μ) ≤ 2 * ∫ x, e x ∂μ := by
  have z := risk_tail μ s e r h
  linarith [(abs_le.mp (z A mr ie ia bound)).2, (abs_le.mp (z C mr ie ic bound)).1,
    best _ A C b bp keep drop size]

-- A top-L selection can break ties arbitrarily. The conclusion includes
-- survival and equality of the final set, not its internal ordering.
theorem two_margins {D : Type} (S A R : D → ℝ) (T U C F : Finset D) (a b : ℝ)
    (inc : T ⊆ U) (size : C.card = U.card)
    (sub : F ⊆ C) (outsize : F.card = T.card)
    (first : ∀ x ∈ C, ∀ y ∉ C, A y ≤ A x)
    (last : ∀ x ∈ F, ∀ y ∈ C, y ∉ F → R y ≤ R x)
    (ea : ∀ x, |S x - A x| ≤ a)
    (eb : ∀ x ∈ C, |S x - R x| ≤ b)
    (m1 : ∀ x ∈ T, ∀ y ∉ U, 2*a < S x - S y)
    (m2 : ∀ x ∈ T, ∀ y ∉ T, 2*b < S x - S y) :
    T ⊆ C ∧ F = T := by
  have survive : T ⊆ C := by
    intro x xt
    by_contra xc
    have cu : C ⊆ U := by
      intro y yc
      by_contra yu
      linarith [first y yc x xc, m1 x xt y yu, (abs_le.mp (ea x)).2, (abs_le.mp (ea y)).1]
    exact xc ((Finset.eq_of_subset_of_card_le cu size.ge).symm ▸ inc xt : x ∈ C)
  refine ⟨survive, Eq.symm (Finset.eq_of_subset_of_card_le ?_ outsize.le)⟩
  intro x xt
  by_contra xf
  have ft : F ⊆ T := by
    intro y yf
    by_contra yt
    linarith [last y yf x (survive xt) xf, m2 x xt y yt, (abs_le.mp (eb x (survive xt))).2,
      (abs_le.mp (eb y (sub yf))).1]
  exact xf ((Finset.eq_of_subset_of_card_le ft outsize.ge).symm ▸ xt : x ∈ F)

#print axioms support_bound
#print axioms dot_error
#print axioms omission
#print axioms best
#print axioms risk_tail
#print axioms regret
#print axioms two_margins
end SparseMaxSim
