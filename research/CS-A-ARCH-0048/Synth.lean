import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0048.
namespace Synth
open Finset
variable {X : Type} [Fintype X]
abbrev Signal (X : Type) := (X → Bool) × ℕ
def extend (u v : Signal X) (g : Bool → Bool → Bool) : Signal X :=
  (fun x => g (u.1 x) (v.1 x), max u.2 v.2 + 1)

inductive Net (s : Finset (Signal X)) : ℕ → Finset (Signal X) → Prop
| inputs : Net s 0 s
| add {k t} (prev : Net s k t) {u v} (hu : u ∈ t) (hv : v ∈ t)
    (g : Bool → Bool → Bool) : Net s (k+1) (insert (extend u v g) t)

def successors (t : Finset (Signal X)) :=
  t.biUnion fun u => t.biUnion fun v =>
    (univ : Finset (Bool → Bool → Bool)).image fun g => insert (extend u v g) t

def reach (s : Finset (Signal X)) : ℕ → Finset (Finset (Signal X))
  | 0 => {s}
  | n+1 => let r := reach s n; r ∪ r.biUnion successors

theorem exactReach (s t : Finset (Signal X)) (n : ℕ) :
    t ∈ reach s n ↔ ∃ k ≤ n, Net s k t := by
  induction n generalizing t with
  | zero =>
    simp only [reach,mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0,le_rfl,.inputs⟩
    · rintro ⟨k,h,b⟩
      have hk : k = 0 := by omega
      subst k
      cases b
      rfl
  | succ n ih =>
    simp only [reach,mem_union,mem_biUnion,successors,mem_image,mem_univ,true_and]
    constructor
    · rintro (old|⟨w,hw,u,hu,v,hv,g,rfl⟩)
      · obtain ⟨k,h,b⟩ := (ih t).mp old
        exact ⟨k,by omega,b⟩
      · obtain ⟨k,h,b⟩ := (ih w).mp hw
        exact ⟨k+1,by omega,.add b hu hv g⟩
    · rintro ⟨k,h,b⟩
      by_cases e : k ≤ n
      · exact Or.inl ((ih t).mpr ⟨k,e,b⟩)
      right
      cases b with
      | inputs => omega
      | add prev hu hv g => exact ⟨_,(ih _).mpr ⟨_,by omega,prev⟩,_,hu,_,hv,g,rfl⟩

def delivers (t : Finset (Signal X)) (outputs : Finset (X → Bool)) (d : ℕ) :=
  ∀ o ∈ outputs, ∃ w ∈ t, w.1 = o ∧ w.2 ≤ d

theorem exactCost (s : Finset (Signal X)) (outputs : Finset (X → Bool)) (n d : ℕ) :
    (∃ t ∈ reach s n, delivers t outputs d) ↔
    ∃ k ≤ n, ∃ t, Net s k t ∧ delivers t outputs d := by
  constructor
  · rintro ⟨t,h,o⟩
    obtain ⟨k,l,b⟩ := (exactReach s t n).mp h
    exact ⟨k,l,t,b,o⟩
  · rintro ⟨k,l,t,b,o⟩
    exact ⟨t,(exactReach s t n).mpr ⟨k,l,b⟩,o⟩
end Synth
#print axioms Synth.exactCost
