import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Tail

def misses (d : ℕ) (xs : List ℕ) := (xs.filter (fun t => decide (d < t))).length

def summary (w d : ℕ) (xs : List ℕ) := min w (misses d xs)

theorem append (w d : ℕ) (xs ys : List ℕ) :
    summary w d (xs ++ ys) = min w (summary w d xs + summary w d ys) := by
  simp only [summary, misses, List.filter_append, List.length_append]
  omega

theorem prune (w : ℕ) (xs ys zs : List ℕ)
    (dom : ∀ d, summary w d xs ≤ summary w d ys) :
    ∀ d, summary w d (xs ++ zs) ≤ summary w d (ys ++ zs) := by
  intro d
  rw [append,append]
  have := dom d
  omega

theorem deadline (k d : ℕ) (xs : List ℕ) (hk : k ≤ xs.length) :
    summary (xs.length-k+1) d xs < xs.length-k+1 ↔
    k ≤ (xs.filter (fun t => decide (t ≤ d))).length := by
  have part : misses d xs + (xs.filter (fun t => decide (t ≤ d))).length = xs.length := by
    clear hk
    unfold misses
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases h : d < x
      · simp [h,not_le.mpr h]
        omega
      · simp [h,le_of_not_gt h]
        omega
  unfold summary
  omega

theorem keep (w d : ℕ) (xs : List ℕ)
    (ordered : ∀ x ∈ xs.take w, ∀ y ∈ xs.drop w, y ≤ x) :
    misses d (xs.take w) = summary w d xs := by
  have eq : misses d xs = misses d (xs.take w) + misses d (xs.drop w) := by
    conv => lhs; rw [← List.take_append_drop w xs]
    simp only [misses,List.filter_append,List.length_append]
  have bound : misses d (xs.take w) ≤ w := by
    unfold misses
    exact le_trans (List.length_filter_le _ _) (by simp)
  unfold summary
  rw [eq]
  by_cases h : ∃ y ∈ xs.drop w, d < y
  · obtain ⟨y,hy,hd⟩ := h
    have all : (xs.take w).filter (fun t => decide (d < t)) = xs.take w :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (lt_of_lt_of_le hd (ordered x hx y hy)))
    have len : w ≤ xs.length := by
      by_contra! bad
      simp [List.drop_eq_nil_of_le bad.le] at hy
    have e : misses d (xs.take w) = w := by simp [misses,all,min_eq_left len]
    omega
  · have e : misses d (xs.drop w) = 0 := by
      have empty : (xs.drop w).filter (fun t => decide (d < t)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨a,b⟩ := List.mem_filter.mp hy
        exact h ⟨y,a,of_decide_eq_true b⟩
      simp [misses,empty]
    omega

end Tail
#print axioms Tail.deadline
#print axioms Tail.prune
#print axioms Tail.keep
