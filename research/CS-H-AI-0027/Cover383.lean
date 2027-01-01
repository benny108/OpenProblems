import Mathlib.Analysis.Real.Sqrt
namespace ShellLift
abbrev BitVecN (n : ℕ) := Fin n → Bool
def Neighbor {n : ℕ} (x c : BitVecN n) : Prop :=
  ∃ i, x i ≠ c i ∧ ∀ j, j ≠ i → x j = c j

def Closed {n : ℕ} {I : Type} (C : I → BitVecN n) : Prop :=
  ∀ x, ∃ i, x = C i ∨ Neighbor x (C i)

def OpenCover {n : ℕ} {I : Type} (C : I → BitVecN n) : Prop :=
  ∀ x, ∃ i, Neighbor x (C i)

def lift {n : ℕ} {I : Type} (C : I → BitVecN n) (p : Bool × I) : BitVecN (n+1) :=
  Fin.cons p.1 (C p.2)

theorem doubling {n : ℕ} {I : Type} (C : I → BitVecN n) (h : Closed C) :
    OpenCover (lift C) := by
  intro x
  obtain ⟨i,he|⟨a,ha,hb⟩⟩ := h (fun j => x j.succ)
  · refine ⟨(!x 0,i),0,?_,?_⟩
    · simp [lift]
    · intro j
      refine Fin.cases ?_ (fun k _ => ?_) j
      · simp
      · simpa [lift] using congrFun he k
  · refine ⟨(x 0,i),a.succ,?_,?_⟩
    · simpa [lift] using ha
    · intro j
      refine Fin.cases ?_ (fun k hk => ?_) j
      · simp [lift]
      · simpa [lift] using hb k (fun e => hk (congrArg Fin.succ e))

theorem density (n k : ℕ) :
    (n+1)*(2*k)*2^n = ((n+1)*k)*2^(n+1) := by ring
#print axioms doubling
end ShellLift
