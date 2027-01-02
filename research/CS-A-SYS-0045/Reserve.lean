import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Lease

-- Maximum final length is u+1. Positive integer appends imply unfinished
-- prefixes lie in [1,u]. A completed prefix is immediately released.
def unfinished (u : ℕ) (xs : List ℕ) := ∀ x ∈ xs, 0 < x ∧ x ≤ u

def safe (B u n : ℕ) :=
  ∀ xs : List ℕ, xs.length = n → unfinished u xs →
    ∀ y : ℕ, y ≤ u+1 → xs.sum + y ≤ B

theorem load (u : ℕ) (xs : List ℕ) (h : unfinished u xs) :
    xs.length ≤ xs.sum ∧ xs.sum ≤ xs.length*u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons,List.sum_cons,Nat.add_mul,one_mul]
    omega

theorem full (n u : ℕ) :
    (List.replicate n u).sum = n*u := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.add_mul,one_mul,Nat.add_comm]

theorem threshold (B u n : ℕ) (hu : 0 < u) :
    safe B u n ↔ (n+1)*u+1 ≤ B := by
  rw [Nat.add_mul,one_mul]
  constructor
  · intro h
    have valid : unfinished u (List.replicate n u) := by
      intro x hx
      have e := (List.mem_replicate.mp hx).2
      subst x
      exact ⟨hu,le_rfl⟩
    have b := h _ (List.length_replicate ..) valid (u+1) le_rfl
    rw [full] at b
    omega
  · intro h xs len v y hy
    have b := (load u xs v).2
    rw [len] at b
    omega

def slack (u : ℕ) (xs : List ℕ) := xs.length*u+1-xs.sum

theorem headroom (B u : ℕ) (xs : List ℕ) (v : unfinished u xs)
    (live : xs ≠ []) (hu : 0 < u) :
    safe B u (xs.length-1) ↔ xs.sum + slack u xs ≤ B := by
  rw [threshold B u _ hu, Nat.sub_add_cancel (show 1 ≤ xs.length by
    cases xs with
    | nil => contradiction
    | cons => simp)]
  have h := (load u xs v).2
  unfold slack
  omega

theorem slots (B u n : ℕ) (hu : 0 < u) (hb : 0 < B) :
    safe B u n ↔ n+1 ≤ (B-1)/u := by
  rw [threshold B u n hu,Nat.le_div_iff_mul_le hu]
  omega

theorem peakGap (n u : ℕ) :
    (n+1)*(u+1) = (n+1)*u+1+n := by
  rw [Nat.mul_add,mul_one]
  omega
-- A scheduler allowed to block ready turns can select a focus and run it
-- to completion. xs lists the parked prefixes and x is a largest prefix.
def canStart (B M : ℕ) (ys : List ℕ) :=
  ∃ y ∈ ys, ys.sum + M ≤ B + y

theorem focus (B M x : ℕ) (xs : List ℕ) (largest : ∀ y ∈ xs, y ≤ x) :
    canStart B M (x::xs) ↔ xs.sum + M ≤ B := by
  constructor
  · rintro ⟨y,hy,h⟩
    have le : y ≤ x := by
      rcases List.mem_cons.mp hy with e|i
      · exact e.le
      · exact largest y i
    rw [List.sum_cons] at h
    omega
  · intro h
    exact ⟨x,by simp,by rw [List.sum_cons]; omega⟩

theorem invariant (B M : ℕ) (xs : List ℕ) (h : xs.sum+M ≤ B) :
    (∀ y ≤ M, xs.sum+y ≤ B) ∧
    (∀ ys : List ℕ, ys.sum ≤ xs.sum → ys.sum+M ≤ B) := by
  constructor
  · intro y hy
    omega
  · intro ys hy
    omega

theorem separate :
    canStart 4 3 [2,1] ∧ ¬ safe 4 2 1 := by
  constructor
  · exact ⟨2,by simp,by decide⟩
  · rw [threshold 4 2 1 (by decide)]
    decide

end Lease
#print axioms Lease.headroom
#print axioms Lease.slots
#print axioms Lease.focus
