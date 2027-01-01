import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Honest
noncomputable section
variable {I : Type} [Fintype I]
def L (w f : I → ℝ) := ∑ i, w i * f i
def inner (m f g : I → ℝ) := ∑ i, m i * f i * g i
def ratio (w m f : I → ℝ) := L w f / (1+inner m f f)
def mix (f g : I → ℝ) (t : ℝ) := fun i => f i+t*(g i-f i)
structure Class (K : Set (I → ℝ)) : Prop where
  compact : IsCompact K
  zero : (fun _ => 0) ∈ K
  symm : ∀ f ∈ K, (fun i => -f i) ∈ K
  segment : ∀ f ∈ K, ∀ g ∈ K, ∀ t : ℝ, 0 < t → t ≤ 1 → mix f g t ∈ K
  bound : ∀ f ∈ K, ∀ i, |f i| ≤ 1
variable {K : Set (I → ℝ)} {w m : I → ℝ}
lemma pos (hm : ∀ i, 0 ≤ m i) (f : I → ℝ) : 0 ≤ inner m f f := by
  apply Finset.sum_nonneg
  intro i _
  rw [mul_assoc]
  exact mul_nonneg (hm i) (mul_self_nonneg _)
lemma choose (C : Class K) (hm : ∀ i, 0 ≤ m i) (w : I → ℝ) :
    ∃ f ∈ K, ∀ g ∈ K, ratio w m g ≤ ratio w m f := by
  have c : Continuous (ratio w m) := by
    unfold ratio L inner
    apply Continuous.div
    · apply continuous_finsetSum;intro i _;fun_prop
    · apply continuous_const.add;apply continuous_finsetSum;intro i _;fun_prop
    · intro f;exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (pos hm f))
  exact C.compact.exists_isMaxOn ⟨_,C.zero⟩ c.continuousOn
lemma tangent {a b : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → t*a ≤ t^2*b) : a ≤ 0 := by
  by_contra! e
  let t := a/(a+|b|)
  have p : 0 < t := by unfold t;positivity
  have q : t ≤ 1 := by unfold t;rw [div_le_one (by positivity)];linarith [abs_nonneg b]
  have r : t*(a+|b|)=a := div_mul_cancel₀ _ (by positivity)
  have k : a ≤ t*b := by
    apply le_of_mul_le_mul_left _ p
    nlinarith only [h t p q]
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self b) p.le]
lemma variational (C : Class K) (hm : ∀ i, 0 ≤ m i)
    {f : I → ℝ} (hf : f ∈ K) (opt : ∀ g ∈ K, ratio w m g ≤ ratio w m f)
    (g : I → ℝ) (hg : g ∈ K) :
    L w g - 2*ratio w m f*inner m f g ≤ ratio w m f*(1-inner m f f) := by
  let R := ratio w m f
  have z : R*(1+inner m f f)=L w f := div_mul_cancel₀ _ (by linarith [pos hm f])
  let d := fun i => g i-f i
  have a : L w g-L w f-2*R*(inner m f g-inner m f f) ≤ 0 := by
    apply tangent (b:=R*inner m d d)
    intro t ht u
    have k := (div_le_iff₀ (show 0 < 1+inner m (mix f g t) (mix f g t) by
      linarith [pos hm (mix f g t)])).mp (opt _ (C.segment f hf g hg t ht u))
    have h : L w (mix f g t) = L w f+t*(L w g-L w f) := by
      unfold L mix
      rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _;ring
    have e : inner m (mix f g t) (mix f g t) =
        inner m f f + 2*t*(inner m f g-inner m f f)+t^2*inner m d d := by
      unfold inner mix d
      rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
        ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _;ring
    rw [h,e] at k
    change _ ≤ R * _ at k
    linarith only [k,z]
  change L w g - 2*R*inner m f g ≤ R*(1-inner m f f)
  linarith only [a,z]
theorem certificate (C : Class K) (hm : ∀ i, 0 ≤ m i) (w : I → ℝ) :
    ∃ f ∈ K, inner m f f ≤ 1 ∧ 0 ≤ ratio w m f ∧
    ratio w m f ≤ L w f ∧ ∀ g ∈ K,
      |L w g - 2*ratio w m f*inner m f g| ≤ ratio w m f := by
  obtain ⟨f,hf,h⟩ := choose C hm w
  have a : 0 ≤ ratio w m f := by simpa [ratio,L,inner] using h _ C.zero
  have k := variational C hm hf h
  have z : ratio w m f*(1+inner m f f)=L w f := div_mul_cancel₀ _ (by linarith [pos hm f])
  by_cases b : ratio w m f = 0
  · refine ⟨_,C.zero,by simp [inner],by simp [ratio,L],by simp [ratio,L],?_⟩
    intro g hg
    have r := k g hg
    have s := k _ (C.symm g hg)
    rw [b] at r s
    simp [L,inner,ratio] at r s ⊢
    exact le_antisymm r s
  have p := lt_of_le_of_ne a (Ne.symm b)
  have u := k _ C.zero
  simp only [L,inner,mul_zero,Finset.sum_const_zero,sub_zero] at u
  have v := nonneg_of_mul_nonneg_right u p
  refine ⟨f,hf,sub_nonneg.mp v,a,by nlinarith [pos hm f],?_⟩
  intro g hg
  have r := k g hg
  have s := k _ (C.symm g hg)
  simp only [L,inner,mul_neg,Finset.sum_neg_distrib] at s
  have t := mul_nonneg a (pos hm f)
  unfold L inner at *
  rw [abs_le];constructor <;> linarith only [s,r,t]
end
end Honest
#print axioms Honest.certificate
