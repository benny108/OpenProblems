import Fixed377
import Mathlib.Combinatorics.SetFamily.Shatter
namespace Bank
open Finset
variable {X J H : Type} [Fintype X] [DecidableEq X] [Fintype J] [Fintype H]
theorem family (F : X → J → ℝ) (A : Finset (Finset X))
    (fits : ∀ u ∈ A, ∃ w : J → ℝ, ∀ x, x ∈ u ↔ ∑ j, F x j * w j < 0) :
    A.card ≤ ∑ k ∈ Iic (Fintype.card J), (Fintype.card X).choose k := by
  have dim : A.vcDim ≤ Fintype.card J := by
    apply Finset.sup_le
    intro s hs
    have sh := mem_shatterer.mp hs
    suffices Fintype.card ↥s ≤ Fintype.card J by simpa using this
    apply FixedFeatures.lower (fun x : ↥s => F x.val)
    intro f
    let t := s.filter (fun x => ∃ h : x ∈ s, f ⟨x,h⟩ = true)
    obtain ⟨u,hu,eq⟩ := sh (show t ⊆ s from filter_subset _ _)
    obtain ⟨w,hw⟩ := fits u hu
    refine ⟨w,fun x => ?_⟩
    rw [← hw]
    have e := Finset.ext_iff.mp eq x.val
    simpa [t,x.property] using e.symm
  exact (card_le_card_shatterer A).trans (card_shatterer_le_sum_vcDim.trans
    (sum_le_sum_of_subset (Iic_subset_Iic.mpr dim)))

theorem bank (F : H → X → J → ℝ)
    (univFit : ∀ u : Finset X, ∃ h : H, ∃ w : J → ℝ,
      ∀ x, x ∈ u ↔ ∑ j, F h x j * w j < 0) :
    2^(Fintype.card X) ≤ Fintype.card H *
      ∑ k ∈ Iic (Fintype.card J), (Fintype.card X).choose k := by
  classical
  let A := fun h => (univ : Finset (Finset X)).filter fun u =>
    ∃ w : J → ℝ, ∀ x, x ∈ u ↔ ∑ j, F h x j * w j < 0
  have cov : (univ : Finset (Finset X)) ⊆ univ.biUnion A := by
    intro u _
    obtain ⟨h,hw⟩ := univFit u
    exact mem_biUnion.mpr ⟨h,mem_univ _,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have h := (card_le_card cov).trans card_biUnion_le
  have b := h.trans (sum_le_sum fun i _ => family (F i) (A i)
    (fun _ hu => (mem_filter.mp hu).2))
  simpa using b
#print axioms bank
end Bank
