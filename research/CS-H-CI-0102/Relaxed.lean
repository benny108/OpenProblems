import Triple

namespace Folded
/- Fixed and lower-bounded gaps give different decisions even with identical
   caps and target vector. Positive group means in {(.26,.2,.2),(.26,1,1)}
   are enough for an indistinguishable mixture. -/

set_option maxHeartbeats 1200000 in
theorem hidden :
    ∀ f : Int → Int → Int → Rat,
    (7/8)*mix3 (13/50) (1/5) (1/5) f + (1/8)*mix3 (13/50) 1 1 f =
    mix3 (39/200) (2/5) (2/5) f := by
  intro f
  unfold mix3 eval3 toss
  grind

def nullTest (f : Int → Int → Int → Rat) (s : Rat) :=
  ∀ a b c, cap a (1/5) → cap b (2/5) → cap c (2/5) → eval3 a b c f ≤ s

theorem relaxedLower (f : Int → Int → Int → Rat) (s t : Rat) (u : nullTest f s)
    (v : ∀ a b c, ((target (13/50) a ∧ target (1/5) b ∧ target (1/5) c) ∨
      (target (13/50) (-a) ∧ target (1/5) (-b) ∧ target (1/5) (-c))) →
      1 - eval3 a b c f ≤ t) : 1 ≤ s+t := by
  have m : mix3 (39/200) (2/5) (2/5) f ≤ s := by
    have a := u (39/200) (2/5) (2/5) (by unfold cap; grind) (by unfold cap; grind)
      (by unfold cap; grind)
    have b := u (-(39/200)) (-(2/5)) (-(2/5)) (by unfold cap; grind) (by unfold cap; grind)
      (by unfold cap; grind)
    unfold mix3; grind
  have q (x : Rat) (p : target (1/5) x) : 1 - mix3 (13/50) x x f ≤ t := by
    have a := v (13/50) x x (Or.inl ⟨by unfold target; grind,p,p⟩)
    have b := v (-(13/50)) (-x) (-x) (Or.inr (by simp; unfold target at *; grind))
    unfold mix3; grind
  have x := q (1/5) (by unfold target; grind)
  have y := q 1 (by unfold target; grind)
  have := hidden f
  grind

def fixedRule (x y z : Int) : Rat := (2*(x:Rat)*y+2*(x:Rat)*z-(y:Rat)*z+5)/8
theorem fixedLegal (x y z : Int) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) : 0 ≤ fixedRule x y z ∧ fixedRule x y z ≤ 1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    simp [fixedRule] <;> grind

theorem fixedLaw (a b c : Rat) :
    eval3 a b c fixedRule = (2*a*b+2*a*c-b*c+5)/8 := by
  unfold eval3 fixedRule toss
  simp
  grind

theorem fixedUpper : nullTest fixedRule (129/200) ∧
    eval3 (13/50) (1/5) (1/5) fixedRule = 323/500 ∧
    eval3 (-(13/50)) (-(1/5)) (-(1/5)) fixedRule = 323/500 := by
  rw [fixedLaw, fixedLaw]
  refine ⟨?_,by grind,by grind⟩
  intro a b c ha hb hc
  unfold cap at *
  have p := Rat.mul_nonneg (show 0 ≤ 2/5-b by grind) (show 0 ≤ 2/5-c by grind)
  have q := Rat.mul_nonneg (show 0 ≤ 2/5+b by grind) (show 0 ≤ 2/5+c by grind)
  rw [fixedLaw]
  by_cases h : 0 ≤ b+c
  · have := Rat.mul_nonneg (show 0 ≤ 1/5-a by grind) h
    grind
  have := Rat.mul_nonneg (show 0 ≤ 1/5+a by grind) (show 0 ≤ -(b+c) by grind)
  grind

def fixedNullMix (f : Int → Int → Int → Rat) :=
  5/8 * mix3 (1/5) (2/5) (2/5) f +
  3/16 * mix3 (1/5) (2/5) (-(2/5)) f +
  3/16 * mix3 (1/5) (-(2/5)) (2/5) f

set_option maxHeartbeats 1500000 in
theorem fixedDual (f : Int → Int → Int → Rat) :
    mix3 (13/50) (1/5) (1/5) f - fixedNullMix f =
    1/2000*(f 1 1 1 + f (-1) (-1) (-1) - f (-1) 1 1 - f 1 (-1) (-1)) := by
  unfold fixedNullMix mix3 eval3 toss
  grind

theorem fixedLower (f : Int → Int → Int → Rat) (s t : Rat)
    (legal : ∀ x y z : Int, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) →
      0 ≤ f x y z ∧ f x y z ≤ 1)
    (nul : nullTest f s)
    (h₁ : 1 - eval3 (13/50) (1/5) (1/5) f ≤ t)
    (h₂ : 1 - eval3 (-(13/50)) (-(1/5)) (-(1/5)) f ≤ t) :
    999/1000 ≤ s+t := by
  have bound (b c : Rat) (y : cap b (2/5)) (z : cap c (2/5)) :
      mix3 (1/5) b c f ≤ s := by
    have h := nul (1/5) b c (by unfold cap; grind) y z
    have h' := nul (-(1/5)) (-b) (-c) (by unfold cap; grind)
      (by unfold cap at y ⊢; grind) (by unfold cap at z ⊢; grind)
    unfold mix3; grind
  have m : fixedNullMix f ≤ s := by
    have p : cap (2/5) (2/5) := by unfold cap; grind
    have n : cap (-(2/5)) (2/5) := by unfold cap; grind
    have a := bound _ _ p p
    have b := bound _ _ p n
    have c := bound _ _ n p
    unfold fixedNullMix; grind
  have q : 1 - mix3 (13/50) (1/5) (1/5) f ≤ t := by unfold mix3; grind
  have p : (1:Int) = 1 ∨ (1:Int) = -1 := Or.inl rfl
  have n : (-1:Int) = 1 ∨ (-1:Int) = -1 := Or.inr rfl
  have a := legal _ _ _ p p p
  have b := legal _ _ _ n n n
  have c := legal _ _ _ n p p
  have d := legal _ _ _ p n n
  have e := fixedDual f
  grind

#print axioms relaxedLower
#print axioms fixedLower
#print axioms fixedLegal
#print axioms fixedUpper
end Folded
