import Mathlib.Data.Nat.Basic
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace LiveRule
-- Half-open spans. The child's first endpoint is no later than its
-- occurrence in the first parent. Its last is at least the second one.
theorem childLive (start next len offset size first last : ℕ)
    (disjoint : start + len ≤ next) (positive : 0 < size)
    (inside : offset + size ≤ len)
    (earliest : first ≤ start + offset + size)
    (latest : next + offset + size ≤ last) :
    (first < start + len ∨ first = start + len) ∧ start + len < last := by
  omega

theorem forget (start next len offset size last cut : ℕ)
    (disjoint : start + len ≤ next) (positive : 0 < size)
    (latest : next + offset + size ≤ last)
    (expired : last ≤ cut) : start + len < cut := by
  omega

theorem cappedGap (gap longest size : ℕ) (fits : size ≤ longest) :
    size ≤ min longest gap + 1 ↔ size ≤ gap + 1 := by
  omega

def Occ (s w : List ℕ) (e : ℕ) : Prop :=
  ∃ l r, s = l ++ w ++ r ∧ e = l.length + w.length

theorem liveSubstring (s before a w b middle after : List ℕ)
    (decomp : s = before ++ (a ++ w ++ b) ++ middle ++ (a ++ w ++ b) ++ after)
    (nonempty : 0 < w.length) :
    let e := before.length + (a ++ w ++ b).length
    (∃ i, Occ s w i ∧ i ≤ e) ∧ (∃ j, Occ s w j ∧ e < j) := by
  subst s
  constructor
  · refine ⟨(before ++ a).length + w.length, ?_, ?_⟩
    · exact ⟨before ++ a, b ++ middle ++ (a ++ w ++ b) ++ after,
        by simp [List.append_assoc],rfl⟩
    · simp only [List.length_append];omega
  · let l := before ++ (a ++ w ++ b) ++ middle ++ a
    refine ⟨l.length + w.length, ⟨l,b ++ after,by simp [l,List.append_assoc],rfl⟩,?_⟩
    simp only [l,List.length_append];omega
#print axioms LiveRule.liveSubstring
#print axioms LiveRule.forget
#print axioms LiveRule.cappedGap
