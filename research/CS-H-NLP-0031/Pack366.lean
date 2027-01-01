import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace BoundaryPacking
variable {E R : Type} [Fintype E] [Fintype R] [DecidableEq R]
def edges (label : E → R) (r : R) := Finset.univ.filter (fun e => label e = r)
lemma mass (label : E → R) :
    ∑ r, (edges label r).card = Fintype.card E := by
  have t (r : R) : (edges label r).card = ∑ e, if label e = r then 1 else (0:ℕ) := by
    rw [← Finset.sum_filter];simp [edges]
  simp_rw [t]
  rw [Finset.sum_comm]
  simp
theorem sevenTwelfths [DecidableEq E] (label : E → R) (marked : Finset E) (k g value : ℕ)
    (rules : Fintype.card R ≤ k) (budget : g ≤ k)
    (cap : ∀ r, (edges label r).card ≤ 2)
    (touch : marked.card ≤ 6*g)
    (maximal : g < k → ∀ r, ((edges label r) \ marked).card ≤ 1)
    (achieved : k+g ≤ value ∨ Fintype.card E ≤ value) :
    7*Fintype.card E ≤ 12*value := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => cap r)
  rw [mass] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  by_cases lt : g < k
  · let U := {e : E // e ∉ marked}
    let f : U → R := fun e => label e.val
    have inj : Function.Injective f := by
      intro a b eq
      apply Subtype.ext
      have ma : a.val ∈ edges label (f a) \ marked :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,a.property⟩
      have mb : b.val ∈ edges label (f a) \ marked :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm⟩,b.property⟩
      exact Finset.card_le_one.mp (maximal lt _) _ ma _ mb
    have b := Fintype.card_le_of_injective f inj
    have e : Fintype.card U + marked.card = Fintype.card E := by
      classical
      simp [U,Fintype.card_subtype_compl]
      exact Nat.sub_add_cancel (Finset.card_le_univ marked)
    omega
  · omega
#print axioms BoundaryPacking.sevenTwelfths
