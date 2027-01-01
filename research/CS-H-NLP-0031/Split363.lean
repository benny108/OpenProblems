import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Split
variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq C]
def Legal (clash : A → A → Prop) (f : A → ℝ) : Prop :=
  ∀ i j, clash i j → f i = 0 ∨ f j = 0
def Best (clash : A → A → Prop) (weight : A → ℝ) (f : A → ℝ) : Prop :=
  (∀ i, f i = 0 ∨ f i = weight i) ∧ Legal clash f ∧
    ∀ g : A → ℝ, (∀ i, g i = 0 ∨ g i = weight i) → Legal clash g →
      ∑ i, g i ≤ ∑ i, f i
theorem combine (clash : A → A → Prop) (weight : A → ℝ) (group : A → C)
    (sep : ∀ i j, clash i j → group i = group j) (f : C → A → ℝ)
    (opt : ∀ c, Best clash (fun i => if group i = c then weight i else 0) (f c)) :
    Best clash weight (fun i => f (group i) i) ∧
    (∑ i, f (group i) i) = ∑ c, ∑ i, f c i := by
  have E : (∑ i, f (group i) i) = ∑ c, ∑ i, f c i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    symm
    apply Finset.sum_eq_single (group i)
    · intro c _ ne
      simpa [Ne.symm ne] using (opt c).1 i
    · simp
  refine ⟨⟨?_,?_,?_⟩,E⟩
  · intro i
    simpa using (opt (group i)).1 i
  · intro i j h
    dsimp only;rw [sep i j h]
    exact (opt (group j)).2.1 i j h
  · intro g hg valid
    have localBound (c : C) :
        (∑ i, if group i = c then g i else 0) ≤ ∑ i, f c i := by
      apply (opt c).2.2
      · intro i
        by_cases e : group i = c
        · simpa only [ite_eq_left e] using hg i
        · simp [e]
      · intro i j h
        rcases valid i j h with e|e
        · left;simp [e]
        · right;simp [e]
    rw [E]
    have b := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => localBound c)
    rw [Finset.sum_comm] at b
    simpa using b
#print axioms Split.combine
