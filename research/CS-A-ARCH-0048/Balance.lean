import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0048.
namespace Balance
variable {A B J K : Type} [Finite A] [Inhabited A] [Inhabited B]
abbrev Word (A B : Type) := Sum (A × Bool) B
def bit : Word A B → Bool
  | .inl (_,b) => b
  | .inr _ => false

omit [Inhabited A] in
theorem unbalanced (f : Word A B → Word A B) (onto : Function.Surjective f)
    (flip : ∀ x, bit (f x) = !(bit x)) : False := by
  have pre (b : B) : ∃ a : A, f (.inl (a,true)) = .inr b := by
    obtain ⟨x,e⟩ := onto (.inr b)
    have h := flip x
    rw [e] at h
    cases x with
    | inr => simp [bit] at h
    | inl p =>
      cases p with
      | mk a v =>
        cases v
        · simp [bit] at h
        · exact ⟨a,e⟩
  have other (a : A) : ∃ c : A, f (.inl (c,true)) = .inl (a,false) := by
    obtain ⟨x,e⟩ := onto (.inl (a,false))
    have h := flip x
    rw [e] at h
    cases x with
    | inr => simp [bit] at h
    | inl p =>
      cases p with
      | mk c v =>
        cases v
        · simp [bit] at h
        · exact ⟨c,e⟩
  classical
  let g := fun a => (other a).choose
  have spec (a) : f (.inl (g a,true)) = .inl (a,false) := (other a).choose_spec
  have inj : Function.Injective g := by
    intro a c eq
    have h := spec a
    rw [eq,spec] at h
    simpa using h.symm
  obtain ⟨a,e⟩ := pre default
  obtain ⟨c,h⟩ := Finite.surjective_of_injective inj a
  rw [← h,spec] at e
  contradiction

def wires {X : Type} (src : X → J → Bool) (dst : X → K → Bool) :=
  ∀ k, (∃ b, ∀ x, dst x k = b) ∨ ∃ j, ∀ x, dst x k = src x j

theorem strict (raw : Word A B ≃ (J → Bool)) (canon : Word A B → K → Bool)
    (k : K) (last : ∀ x, canon x k = bit x)
    (same : ∀ j, j ≠ k → ∀ a, canon (.inl (a,true)) j = canon (.inl (a,false)) j) :
    ¬ wires raw canon ∧ ¬ wires canon raw := by
  have diff (j : J) (h : ∀ x, raw x j = bit x) : False := by
    let f := fun x => raw.symm (fun i => !(raw x i))
    have inv (x) : f (f x) = x := by simp [f]
    apply unbalanced f (fun x => ⟨f x,inv x⟩)
    intro x
    rw [← h, ← h]
    simp [f]
  constructor
  · intro w
    rcases w k with ⟨b,e⟩ | ⟨j,e⟩
    · have h := e (.inl (default,true))
      have g := e (.inl (default,false))
      rw [last] at h g
      simp [bit] at h g
      simp_all
    · exact diff j fun x => (e x).symm.trans (last x)
  · intro w
    have eq : raw (.inl (default,true)) = raw (.inl (default,false)) := by
      funext j
      rcases w j with ⟨b,e⟩ | ⟨i,e⟩
      · rw [e,e]
      · by_cases hi : i = k
        · subst i
          exact (diff j fun x => (e x).trans (last x)).elim
        · rw [e,e,same i hi]
    simpa using raw.injective eq
end Balance
#print axioms Balance.strict
