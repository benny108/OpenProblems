import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Calibrate
variable {I H O R : Type} [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R]

-- obs is the exact queried tuple. U is the set of held-out configurations.
def covers (U : Finset I) (q : ℕ) (e : R) (obs : H → O) (s : H → I → R)
    (predict : O → I → R) :=
  ∀ h, ∃ a : Finset I, a ⊆ U ∧ q ≤ a.card ∧
    ∀ i ∈ a, s h i-e ≤ predict (obs h) i ∧ predict (obs h) i ≤ s h i+e

def compatible (U : Finset I) (q : ℕ) (e : R) (obs : H → O) (s : H → I → R)
    (a : H → Finset I) :=
  (∀ h, a h ⊆ U ∧ q ≤ (a h).card) ∧
  ∀ h g, obs h = obs g → ∀ i ∈ a h, i ∈ a g → s h i-s g i ≤ 2*e

noncomputable def estimator (e : R) (obs : H → O) (s : H → I → R)
    (a : H → Finset I) (o : O) (i : I) : R :=
  sSup {x | ∃ h, obs h = o ∧ i ∈ a h ∧ x = s h i-e}

theorem criterion (U : Finset I) (q : ℕ) (e : R) (obs : H → O) (s : H → I → R) :
    (∃ predict, covers U q e obs s predict) ↔ ∃ a, compatible U q e obs s a := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    unfold covers at hf
    choose a ha using hf
    refine ⟨a,fun h => ⟨(ha h).1,(ha h).2.1⟩,?_⟩
    intro h g eq i ih ig
    have l := ((ha h).2.2 i ih).1
    rw [eq] at l
    linarith [((ha g).2.2 i ig).2]
  · rintro ⟨a,valid,pairs⟩
    refine ⟨estimator e obs s a,?_⟩
    intro h
    refine ⟨a h,(valid h).1,(valid h).2,?_⟩
    intro i hi
    let z : Set R := {x | ∃ g, obs g = obs h ∧ i ∈ a g ∧ x = s g i-e}
    have mem : s h i-e ∈ z := ⟨h,rfl,hi,rfl⟩
    have bound : ∀ x ∈ z, x ≤ s h i+e := by
      rintro x ⟨g,eq,ig,rfl⟩
      linarith [pairs g h eq i ig hi]
    exact ⟨le_csSup ⟨_,bound⟩ mem,csSup_le ⟨_,mem⟩ bound⟩
end Calibrate
#print axioms Calibrate.criterion
