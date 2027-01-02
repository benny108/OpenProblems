import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Algebra.Order.Field.Rat
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Crash
open Finset
variable {I : Type} [DecidableEq I]

-- s contains the pending bit positions. Loss includes unchanged bits
-- and a fixed auxiliary image through the supplied function.
def score (loss : Finset I → ℚ) : ℕ → Finset I → ℚ
  | 0,s => loss s
  | n+1,s => if h : s.Nonempty then
      max (loss s) (s.inf' h fun i => score loss n (s.erase i)) else loss s

def peak (loss : Finset I → ℚ) (s : Finset I) : List I → ℚ
  | [] => loss s
  | i::xs => max (loss s) (peak loss (s.erase i) xs)

def route (s : Finset I) (xs : List I) := xs.Nodup ∧ xs.toFinset = s

theorem first (s : Finset I) (i : I) (xs : List I) :
    route s (i::xs) ↔ i ∈ s ∧ route (s.erase i) xs := by
  simp only [route,List.nodup_cons,List.toFinset_cons]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨mem_insert_self ..,b,(erase_insert (by simpa using a)).symm⟩
  · rintro ⟨h,b,e⟩
    have a : i ∉ xs.toFinset := by rw [e]; exact notMem_erase _ _
    exact ⟨⟨by simpa using a,b⟩,by rw [e,insert_erase h]⟩

theorem decision (loss : Finset I → ℚ) (n : ℕ) (s : Finset I) (len : s.card ≤ n)
    (b : ℚ) :
    score loss n s ≤ b ↔ ∃ xs, route s xs ∧ peak loss s xs ≤ b := by
  induction n generalizing s with
  | zero =>
    have e : s = ∅ := card_eq_zero.mp (by omega)
    subst s
    constructor
    · exact fun h => ⟨[],by simp [route],h⟩
    · rintro ⟨_|⟨i,xs⟩,v,h⟩
      · exact h
      · simp [first] at v
  | succ n ih =>
    rw [score]
    split
    · rename_i ne
      rw [max_le_iff,inf'_le_iff]
      have sub : ∀ i ∈ s, (s.erase i).card ≤ n := by
        intro i hi
        rw [card_erase_of_mem hi]
        omega
      constructor
      · rintro ⟨a,i,hi,h⟩
        obtain ⟨xs,r,p⟩ := (ih _ (sub i hi)).mp h
        exact ⟨i::xs,(first ..).mpr ⟨hi,r⟩,max_le a p⟩
      · rintro ⟨_|⟨i,xs⟩,r,p⟩
        · have e : s = ∅ := by simpa [route] using r.2.symm
          exact (ne.ne_empty e).elim
        · obtain ⟨hi,v⟩ := (first ..).mp r
          rw [peak,max_le_iff] at p
          exact ⟨p.1,i,hi,(ih _ (sub i hi)).mpr ⟨xs,v,p.2⟩⟩
    · rename_i empty
      have e := not_nonempty_iff_eq_empty.mp empty
      subst s
      constructor
      · exact fun h => ⟨[],by simp [route],h⟩
      · rintro ⟨_|⟨i,xs⟩,v,h⟩
        · exact h
        · simp [first] at v

theorem optimum (loss : Finset I → ℚ) (s : Finset I) :
    ∃ xs, route s xs ∧ peak loss s xs = score loss s.card s ∧
      ∀ ys, route s ys → peak loss s xs ≤ peak loss s ys := by
  have lower : ∀ ys, route s ys → score loss s.card s ≤ peak loss s ys :=
    fun ys h => (decision loss s.card s le_rfl _).mpr ⟨ys,h,le_rfl⟩
  obtain ⟨xs,h,l⟩ := (decision loss s.card s le_rfl _).mp le_rfl
  exact ⟨xs,h,le_antisymm l (lower xs h),fun ys v => l.trans (lower ys v)⟩
-- The supplied set is closed under every strictly sublevel transition.
theorem cut (loss : Finset I → ℚ) (s : Finset I) (b : ℚ)
    (inside : Finset I → Prop) (start : loss s < b → inside s)
    (stop : ¬ inside ∅)
    (closed : ∀ x, inside x → ∀ i ∈ x, loss (x.erase i) < b → inside (x.erase i)) :
    b ≤ score loss s.card s := by
  obtain ⟨xs,r,e,best⟩ := optimum loss s
  rw [← e]
  clear e best
  induction xs generalizing s with
  | nil =>
    have emp : s = ∅ := r.2.symm
    subst s
    exact le_of_not_gt fun h => stop (start h)
  | cons i xs ih =>
    obtain ⟨hi,v⟩ := (first ..).mp r
    rw [peak]
    by_cases h : loss s < b
    · exact le_max_of_le_right (ih _ (closed s (start h) i hi) v)
    · exact le_max_of_le_left (le_of_not_gt h)

end Crash
#print axioms Crash.optimum
#print axioms Crash.cut
