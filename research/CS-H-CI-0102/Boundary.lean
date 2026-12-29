import Init

/- Appendix H. The direction predictor is the sign of the difference of two
   likelihoods, with a fair tie. The recursion computes its expected sign,
   including at outcomes of zero mass under both reference directions. -/
namespace Boundary

structure Leaf where
  tag : Nat
  e : Rat
  low : 0 ≤ e
  high : e ≤ 1

abbrev Tree := List Leaf
abbrev Means := Leaf → Rat

def plus (i : Leaf) := (1+i.e)/2
def minus (i : Leaf) := (1-i.e)/2

theorem factors (i : Leaf) : 0 ≤ minus i ∧ minus i ≤ plus i ∧ 0 ≤ plus i := by
  have := i.low
  have := i.high
  unfold plus minus
  grind

def cmp (a b : Rat) : Rat := if b < a then 1 else if a < b then -1 else 0

def predict (t : Means) : Tree → Rat → Rat → Rat
  | [], a, b => cmp a b
  | i::g, a, b =>
    ((1+t i)*predict t g (a*plus i) (b*minus i) +
     (1-t i)*predict t g (a*minus i) (b*plus i))/2

def cap : Means := fun i => i.e
def m (g : Tree) := predict cap g 1 1

theorem flip (t : Means) (g : Tree) (a b : Rat) :
    predict (fun i => -t i) g a b = -predict t g b a := by
  induction g generalizing a b with
  | nil => simp only [predict,cmp]; split <;> split <;> grind
  | cons i g ih =>
    rw [predict,predict,ih,ih]
    grind

theorem mono (g : Tree) (s t : Means)
    (h : ∀ i ∈ g, -1 ≤ s i ∧ s i ≤ t i ∧ t i ≤ 1)
    (a b c d : Rat) (ha : 0 ≤ a) (hd : 0 ≤ d) (ac : a ≤ c) (db : d ≤ b) :
    predict s g a b ≤ predict t g c d := by
  induction g generalizing a b c d with
  | nil => simp only [predict,cmp]; split <;> split <;> grind
  | cons i g ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨l,v,r⟩ := h.1
    obtain ⟨x,y,z⟩ := factors i
    have u := ih h.2 _ _ _ _ (Rat.mul_nonneg ha z) (Rat.mul_nonneg hd x)
      (Rat.mul_le_mul_of_nonneg_right ac z) (Rat.mul_le_mul_of_nonneg_right db x)
    have w := ih h.2 _ _ _ _ (Rat.mul_nonneg ha x) (Rat.mul_nonneg hd z)
      (Rat.mul_le_mul_of_nonneg_right ac x) (Rat.mul_le_mul_of_nonneg_right db z)
    have e := Rat.mul_le_mul_of_nonneg_left y ha
    have f := Rat.mul_le_mul_of_nonneg_left y hd
    have k := Rat.mul_le_mul_of_nonneg_right ac z
    have j := Rat.mul_le_mul_of_nonneg_right db z
    have o := ih h.2 (a*minus i) (b*plus i) (c*plus i) (d*minus i)
      (Rat.mul_nonneg ha x) (Rat.mul_nonneg hd x) (by grind) (by grind)
    have p := Rat.mul_le_mul_of_nonneg_left u (show 0 ≤ 1+s i by grind)
    have q := Rat.mul_le_mul_of_nonneg_left w (show 0 ≤ 1-t i by grind)
    have n := Rat.mul_le_mul_of_nonneg_left o (show 0 ≤ t i-s i by grind)
    rw [predict,predict]
    grind

theorem nullBounds (g : Tree) (s : Means)
    (h : ∀ i ∈ g, -i.e ≤ s i ∧ s i ≤ i.e) :
    -m g ≤ predict s g 1 1 ∧ predict s g 1 1 ≤ m g := by
  have u := mono g s cap (by
    intro i hi
    have := h i hi
    have := i.high
    unfold cap; grind) 1 1 1 1 (by grind) (by grind) (by grind) (by grind)
  have l := mono g (fun i => -cap i) s (by
    intro i hi
    have := h i hi
    have := i.high
    unfold cap; grind) 1 1 1 1 (by grind) (by grind) (by grind) (by grind)
  rw [flip] at l
  exact ⟨l,u⟩

theorem altBound (g : Tree) (s : Means)
    (h : ∀ i ∈ g, i.e ≤ s i ∧ s i ≤ 1) :
    m g ≤ predict s g 1 1 := by
  apply mono
  · intro i hi
    have := h i hi
    have := i.low
    unfold cap; grind
  all_goals grind

def B : Tree → Rat
  | [] => 1
  | i::g => (1-i.e*i.e)*B g

def loss (g : Tree) (a b : Rat) :=
  a*(1-predict cap g a b)+b*(1+predict (fun i => -cap i) g a b)

theorem splitLoss (i : Leaf) (g : Tree) (a b : Rat) :
    loss (i::g) a b = loss g (a*plus i) (b*minus i)+loss g (a*minus i) (b*plus i) := by
  simp only [loss, predict,cap,plus,minus]
  grind

theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have n : 0 ≤ -x := by grind
  have := Rat.mul_nonneg n n
  grind

theorem bound (g : Tree) (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    loss g a b * loss g a b ≤ 4*a*b*B g := by
  induction g generalizing a b with
  | nil =>
    simp only [loss,predict,cmp,B]
    split
    · have := Rat.mul_nonneg hb (show 0 ≤ a-b by grind)
      grind
    · split
      · have := Rat.mul_nonneg ha (show 0 ≤ b-a by grind)
        grind
      · have : a = b := by grind
        subst a; grind
  | cons i g ih =>
    obtain ⟨x,_,z⟩ := factors i
    have u := ih _ _ (Rat.mul_nonneg ha z) (Rat.mul_nonneg hb x)
    have v := ih _ _ (Rat.mul_nonneg ha x) (Rat.mul_nonneg hb z)
    have w := sq (loss g (a*plus i) (b*minus i)-loss g (a*minus i) (b*plus i))
    rw [splitLoss,B]
    unfold plus minus at *
    grind

theorem affinity (g : Tree) : (1-m g)*(1-m g) ≤ B g := by
  have h := bound g 1 1 (by grind) (by grind)
  unfold loss at h
  rw [flip] at h
  unfold m
  grind

theorem nullError (g : Tree) (s : Means) (h : ∀ i ∈ g, -i.e ≤ s i ∧ s i ≤ i.e)
    (e t : Rat) (l : -e ≤ t) (r : t ≤ e) :
    (1-e*m g)/2 ≤ (1-t*predict s g 1 1)/2 := by
  obtain ⟨a,b⟩ := nullBounds g s h
  have u := Rat.mul_nonneg (show 0 ≤ e+t by grind) (show 0 ≤ m g-predict s g 1 1 by grind)
  have v := Rat.mul_nonneg (show 0 ≤ e-t by grind) (show 0 ≤ m g+predict s g 1 1 by grind)
  grind

theorem altError (g : Tree) (s : Means) (h : ∀ i ∈ g, i.e ≤ s i ∧ s i ≤ 1) :
    (1-predict s g 1 1)/2 ≤ (1-m g)/2 := by
  have := altBound g s h
  grind

/- P/B = 1 + chi^2 between the two product directions for positive B.
   The division-free inequality below also covers zero factors. -/
def P : Tree → Rat
  | [] => 1
  | i::g => (1+3*i.e*i.e)*P g

def S : Tree → Rat
  | [] => 0
  | i::g => i.e*i.e + S g

theorem oneFactor (z : Rat) (l : 0 ≤ z) (r : z ≤ 1) :
    0 ≤ (1+3*z)*(1-z)^3 ∧ (1+3*z)*(1-z)^3 ≤ 1 := by
  have u : 0 ≤ 1-z := by grind
  have a := Rat.mul_nonneg (show 0 ≤ 1+3*z by grind) (Rat.mul_nonneg (sq (1-z)) u)
  have b := Rat.mul_nonneg (sq z) (show 0 ≤ 3*(1-z)*(1-z)+2*(1-z)+1 by
    have := sq (1-z); grind)
  grind

theorem product (g : Tree) :
    0 ≤ B g ∧ B g ≤ 1 ∧ 1-B g ≤ S g ∧ P g*(B g)^3 ≤ 1 := by
  induction g with
  | nil => simp only [B,P,S]; grind
  | cons i g ih =>
    have u := Rat.mul_nonneg (show 0 ≤ 1-i.e by have := i.high; grind)
      (show 0 ≤ 1+i.e by have := i.low; grind)
    have v := sq i.e
    have a := Rat.mul_nonneg (show 0 ≤ 1-i.e*i.e by grind) ih.1
    have b := Rat.mul_nonneg v ih.1
    have c := Rat.mul_le_mul_of_nonneg_left ih.2.1 v
    have o := oneFactor _ v (by grind)
    have f := Rat.mul_le_mul_of_nonneg_left ih.2.2.2 o.1
    rw [B,S,P]
    refine ⟨a,by grind,by grind,?_⟩
    have h : (1+3*i.e*i.e)*P g*((1-i.e*i.e)*B g)^3 =
        (1+3*(i.e*i.e))*(1-i.e*i.e)^3*(P g*B g^3) := by grind
    rw [h]
    grind

theorem capCost (g : Tree) : (P g-B g)*(B g)^3 ≤ 4*min 1 (S g) := by
  obtain ⟨a,b,c,d⟩ := product g
  have u := Rat.mul_nonneg (sq (1-B g))
    (show 0 ≤ B g*B g+2*B g+3 by have := sq (B g); grind)
  have e : (P g-B g)*(B g)^3 ≤ 4*(1-B g) := by grind
  grind

#print axioms capCost
#print axioms affinity
#print axioms nullError
#print axioms altError
end Boundary
