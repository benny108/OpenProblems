import Mathlib.Data.List.Basic
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0045.
namespace Escape
variable {E : Type} [DecidableEq E]
def advance (x : E) : List E → List E
  | [] => []
  | y::ys => if x = y then ys else y::ys

theorem greedy (r w : List E) (x : E) :
    r.Sublist (x::w) ↔ (advance x r).Sublist w := by
  cases r with
  | nil => simp [advance]
  | cons y ys =>
    by_cases e : x = y
    · subst y
      simp [advance]
    · rw [List.sublist_cons_iff]
      simp [advance,e,Ne.symm e]

def serves (G : List (List (List E))) (w : List E) :=
  ∀ g ∈ G, ∃ r ∈ g, List.Sublist r w

theorem residual (G : List (List (List E))) (w : List E) (x : E) :
    serves G (x::w) ↔ serves (G.map (List.map (advance x))) w := by
  simp only [serves,List.forall_mem_map,greedy]
  constructor
  · intro h g hg
    obtain ⟨r,hr,e⟩ := h g hg
    exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,e⟩
  · intro h g hg
    obtain ⟨r,hr,e⟩ := h g hg
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact ⟨v,hv,e⟩
end Escape
#print axioms Escape.residual
