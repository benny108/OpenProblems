import Weights
namespace Folded

/-! For target gaps (.4,.2,.2) and caps (.2,.5,.5), one quadratic
    rule separates the composite hypotheses although no two-coordinate
    restriction can do so. Effects are the means of the observed signs. -/
def stat (x y z : Rat) := 10*x*y + 10*x*z - 4*y*z
def rule3 (x y z : Int) : Rat := (stat x y z + 24)/40

def power3 (a b c : Rat) :=
  toss a (fun x => toss b (fun y => toss c (fun z => rule3 x y z)))

theorem power3Law (a b c : Rat) :
    power3 a b c = (stat a b c+24)/40 := by
  unfold power3 toss rule3 stat
  simp
  grind

theorem legal3 (x y z : Int) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) : 0 ≤ rule3 x y z ∧ rule3 x y z ≤ 1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    simp [rule3,stat] <;> grind

theorem null3 (a b c : Rat) (ha : cap a (1/5)) (hb : cap b (1/2)) (hc : cap c (1/2)) :
    power3 a b c ≤ 5/8 := by
  unfold cap at *
  have p := Rat.mul_nonneg (show 0 ≤ 1-2*b by grind) (show 0 ≤ 1-2*c by grind)
  have q := Rat.mul_nonneg (show 0 ≤ 1+2*b by grind) (show 0 ≤ 1+2*c by grind)
  rw [power3Law]
  unfold stat
  by_cases h : 0 ≤ b+c
  · have := Rat.mul_nonneg (show 0 ≤ 1/5-a by grind) h
    grind
  have := Rat.mul_nonneg (show 0 ≤ 1/5+a by grind) (show 0 ≤ -(b+c) by grind)
  grind

theorem pos3 (a b c : Rat) (ha : target (2/5) a) (hb : target (1/5) b)
    (hc : target (1/5) c) : 159/250 ≤ power3 a b c := by
  unfold target at *
  have p := Rat.mul_nonneg (show 0 ≤ a-2/5 by grind) (show 0 ≤ b+c by grind)
  have q := Rat.mul_nonneg (show 0 ≤ b-1/5 by grind) (show 0 ≤ 1-c by grind)
  rw [power3Law]
  unfold stat
  grind

theorem alt3 (a b c : Rat)
    (h : (target (2/5) a ∧ target (1/5) b ∧ target (1/5) c) ∨
         (target (2/5) (-a) ∧ target (1/5) (-b) ∧ target (1/5) (-c))) :
    159/250 ≤ power3 a b c := by
  rcases h with ⟨x,y,z⟩|⟨x,y,z⟩
  · exact pos3 a b c x y z
  have := pos3 _ _ _ x y z
  rw [power3Law] at this ⊢
  unfold stat at *
  grind

/-- Averaging simultaneous sign reversals erases everything but the product. -/
def mix2 (a b : Rat) (f : Int → Int → Rat) :=
  (toss a (fun x => toss b (f x)) + toss (-a) (fun x => toss (-b) (f x)))/2
theorem product2 (a b c d : Rat) (h : a*b = c*d) (f : Int → Int → Rat) :
    mix2 a b f = mix2 c d f := by
  unfold mix2 toss
  grind

def eval2 (a b : Rat) (f : Int → Int → Rat) := toss a (fun x => toss b (f x))

theorem twoImpossible (a b c d s t : Rat) (f : Int → Int → Rat)
    (h : a*b = c*d)
    (nul : ∀ x y, cap x c → cap y d → eval2 x y f ≤ s)
    (ha : target a a) (hb : target b b) (hc : target c c) (hd : target d d)
    (alt : ∀ x y, ((target a x ∧ target b y) ∨ (target a (-x) ∧ target b (-y))) →
      1 - eval2 x y f ≤ t) : 1 ≤ s+t := by
  have c₁ := nul c d (by unfold cap; unfold target at hc; grind)
    (by unfold cap; unfold target at hd; grind)
  have c₂ := nul (-c) (-d) (by unfold cap; unfold target at hc; grind)
    (by unfold cap; unfold target at hd; grind)
  have a₁ := alt a b (Or.inl ⟨ha,hb⟩)
  have a₂ := alt (-a) (-b) (Or.inr (by simp [ha,hb]))
  have eq := product2 a b c d h f
  change (eval2 a b f + eval2 (-a) (-b) f)/2 =
    (eval2 c d f + eval2 (-c) (-d) f)/2 at eq
  grind

theorem pair12 (s t : Rat) (f : Int → Int → Rat)
    (nul : ∀ x y, cap x (1/5) → cap y (1/2) → eval2 x y f ≤ s)
    (alt : ∀ x y, ((target (2/5) x ∧ target (1/5) y) ∨
      (target (2/5) (-x) ∧ target (1/5) (-y))) → 1 - eval2 x y f ≤ t) :
    1 ≤ s+t := by
  apply twoImpossible (2/5) (1/5) (1/5) (2/5) s t f (by grind) _ _ _ _ _ alt
  · intro x y hx hy
    apply nul x y hx
    unfold cap at *
    grind
  all_goals unfold target; grind

theorem pair23 (s t : Rat) (f : Int → Int → Rat)
    (nul : ∀ x y, cap x (1/2) → cap y (1/2) → eval2 x y f ≤ s)
    (alt : ∀ x y, ((target (1/5) x ∧ target (1/5) y) ∨
      (target (1/5) (-x) ∧ target (1/5) (-y))) → 1 - eval2 x y f ≤ t) :
    1 ≤ s+t := by
  have p := nul (1/5) (1/5) (by unfold cap; grind) (by unfold cap; grind)
  have q := alt (1/5) (1/5) (by unfold target; grind)
  grind


def eval3 (a b c : Rat) (f : Int → Int → Int → Rat) :=
  toss a (fun x => toss b (fun y => toss c (f x y)))
def mix3 (a b c : Rat) (f : Int → Int → Int → Rat) :=
  (eval3 a b c f + eval3 (-a) (-b) (-c) f)/2

def nullMix (f : Int → Int → Int → Rat) :=
  29/50 * mix3 (1/5) (1/2) (1/2) f +
  21/100 * mix3 (1/5) (1/2) (-1/2) f +
  21/100 * mix3 (1/5) (-1/2) (1/2) f

set_option maxHeartbeats 1500000 in
theorem dual3 (f : Int → Int → Int → Rat) :
    mix3 (2/5) (1/5) (1/5) f - nullMix f =
    11/2000*(f 1 1 1 + f (-1) (-1) (-1) - f (-1) 1 1 - f 1 (-1) (-1)) := by
  unfold nullMix mix3 eval3 toss
  grind

def Controls3 (f : Int → Int → Int → Rat) (s t : Rat) :=
  (∀ x y z : Int, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) →
    0 ≤ f x y z ∧ f x y z ≤ 1) ∧
  (∀ a b c, cap a (1/5) → cap b (1/2) → cap c (1/2) → eval3 a b c f ≤ s) ∧
  (∀ a b c, ((target (2/5) a ∧ target (1/5) b ∧ target (1/5) c) ∨
    (target (2/5) (-a) ∧ target (1/5) (-b) ∧ target (1/5) (-c))) →
    1 - eval3 a b c f ≤ t)

theorem minimax3 :
    (∃ s t, Controls3 rule3 s t ∧ s+t = 989/1000) ∧
    ∀ f s t, Controls3 f s t → 989/1000 ≤ s+t := by
  constructor
  · refine ⟨5/8,91/250,⟨legal3,null3,?_⟩,by grind⟩
    intro a b c h
    change 1 - power3 a b c ≤ _
    have := alt3 a b c h
    grind
  intro f s t e
  obtain ⟨legal,nul,alt⟩ := e
  have bound (b c : Rat) (y : cap b (1/2)) (z : cap c (1/2)) :
      mix3 (1/5) b c f ≤ s := by
    have h := nul (1/5) b c (by unfold cap; grind) y z
    have h' := nul (-(1/5)) (-b) (-c) (by unfold cap; grind)
      (by unfold cap at y ⊢; grind) (by unfold cap at z ⊢; grind)
    unfold mix3; grind
  have m : nullMix f ≤ s := by
    have p : cap (1/2) (1/2) := by unfold cap; grind
    have n : cap (-1/2) (1/2) := by unfold cap; grind
    have a := bound _ _ p p
    have b := bound _ _ p n
    have c := bound _ _ n p
    unfold nullMix; grind
  have q : 1 - mix3 (2/5) (1/5) (1/5) f ≤ t := by
    have a := alt (2/5) (1/5) (1/5) (by unfold target; grind)
    have b := alt (-(2/5)) (-(1/5)) (-(1/5)) (by unfold target; grind)
    unfold mix3; grind
  have p : (1:Int) = 1 ∨ (1:Int) = -1 := Or.inl rfl
  have n : (-1:Int) = 1 ∨ (-1:Int) = -1 := Or.inr rfl
  have a := legal _ _ _ p p p
  have b := legal _ _ _ n n n
  have c := legal _ _ _ n p p
  have d := legal _ _ _ p n n
  have e := dual3 f
  grind

#print axioms minimax3

#print axioms pair12
#print axioms pair23
end Folded
