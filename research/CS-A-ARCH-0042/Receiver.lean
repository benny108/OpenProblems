import Mathlib.Data.Nat.Find
-- CS-A-ARCH-0042. Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Receiver
variable {C I D Q : Type}
structure Plan (C I D Q : Type) where
  needs : C → I → D → Prop
  counts : Q → ℕ → ℕ → Prop
  lag : ℕ → Prop

def Conflict (p : Plan C I D Q) (i j : I) :=
  ∃ c d e, p.needs c i d ∧ p.needs c j e ∧ d ≠ e

def Implement (p : Plan C I D Q) (T B H : ℕ) :=
  (∃ tag : I → Fin T, ∃ decode : C → Fin T → Option D,
    ∀ c i d, p.needs c i d → decode c (tag i) = some d) ∧
  (∃ occ : Q → ℕ → ℕ → ℕ, ∀ q a r, p.counts q a r →
    r + occ q a r = a ∧ occ q a r ≤ B) ∧
  ∀ k, p.lag k → k ≤ H

def Bound (p : Plan C I D Q) (T B H : ℕ) :=
  (∃ color : I → Fin T, ∀ i j, Conflict p i j → color i ≠ color j) ∧
  (∀ q a r, p.counts q a r → r ≤ a ∧ a ≤ r+B) ∧
  ∀ k, p.lag k → k ≤ H

theorem exact (p : Plan C I D Q) (T B H : ℕ) :
    Implement p T B H ↔ Bound p T B H := by
  classical
  constructor
  · rintro ⟨⟨tag,dec,h⟩,⟨occ,g⟩,l⟩
    refine ⟨⟨tag,?_⟩,?_,l⟩
    · rintro i j ⟨c,d,e,x,y,ne⟩ same
      have f := h c i d x
      rw [same,h c j e y] at f
      exact ne (Option.some.inj f.symm)
    · intro q a r w
      obtain ⟨eq,le⟩ := g q a r w
      omega
  · rintro ⟨⟨tag,h⟩,g,l⟩
    let possible := fun (c : C) (t : Fin T) (d : D) => ∃ i, tag i = t ∧ p.needs c i d
    let dec := fun c t => if w : ∃ d, possible c t d then some w.choose else none
    refine ⟨⟨tag,dec,?_⟩,⟨fun _ a r => a-r,?_⟩,l⟩
    · intro c i d x
      have w : ∃ d, possible c (tag i) d := ⟨d,i,rfl,x⟩
      simp only [dec,dite_eq_left w]
      obtain ⟨j,e,y⟩ := w.choose_spec
      congr 1
      by_contra ne
      exact h j i ⟨c,_,_,y,x,ne⟩ e
    · intro q a r w
      obtain ⟨lo,hi⟩ := g q a r w
      dsimp; omega
end Receiver
#print axioms Receiver.exact
