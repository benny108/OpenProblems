import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0042.
namespace Slots
def Feasible (n h t : ℕ) :=
  ∃ slot : Fin n → Fin h, ∃ tag : Fin n → Fin t,
    ∃ decode : Fin h → Fin t → Option (Fin n),
    ∀ i, decode (slot i) (tag i) = some i

theorem capacity (n h t : ℕ) : Feasible n h t ↔ n ≤ h*t := by
  classical
  constructor
  · rintro ⟨s,a,d,ok⟩
    have inj : Function.Injective (fun i => (s i,a i)) := by
      intro i j e
      have f := congrArg (fun p : Fin h × Fin t => d p.1 p.2) e
      change d (s i) (a i) = d (s j) (a j) at f
      rw [ok,ok] at f
      exact Option.some.inj f
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ inj
  · intro bound
    have le : Fintype.card (Fin n) ≤ Fintype.card (Fin h × Fin t) := by
      simpa [Fintype.card_prod] using bound
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
    let d := fun s a => if w : ∃ i, f i = (s,a) then some w.choose else none
    refine ⟨fun i => (f i).1, fun i => (f i).2,d,?_⟩
    intro i
    have w : ∃ j, f j = ((f i).1,(f i).2) := ⟨i,rfl⟩
    simp only [d,dite_eq_left w]
    exact congrArg some (f.injective w.choose_spec)
end Slots
#print axioms Slots.capacity
