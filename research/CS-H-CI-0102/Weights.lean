import Folded
namespace Folded

/-- With the first sign fair, average over it and over two signs of means y,z.
    The rule accepts the block if |2X+Y+Z| ≥ 2. -/
def toss (m : Rat) (f : Int → Rat) : Rat :=
  ((1+m)*f 1 + (1-m)*f (-1))/2

def pass (y z : Rat) : Rat :=
  toss 0 (fun u => toss y (fun v => toss z (fun w =>
    if 2 ≤ (2*u+v+w).natAbs then 1 else 0)))

theorem passFormula (y z : Rat) : pass y z = (3-y*z)/4 := by
  unfold pass toss
  simp
  grind

def bound3 : List Rat := [0,1/5,1/5]
def mixed3 : List Rat := [0,1/5,-1/5]

theorem weightedFailure :
    Each cap mixed3 bound3 ∧
    pass (1/5) (1/5) = 37/50 ∧ pass (1/5) (-1/5) = 19/25 ∧
    pass (1/5) (1/5)^10 < 1/20 ∧ 1/20 < pass (1/5) (-1/5)^10 := by
  rw [passFormula,passFormula]
  refine ⟨.cons ?_ (.cons ?_ (.cons ?_ .nil)), ?_, ?_, ?_, ?_⟩ <;>
    grind [cap]

#print axioms weightedFailure
end Folded
