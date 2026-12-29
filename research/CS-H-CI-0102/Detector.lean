import Init

/- Rational verification of the product test in Appendix F.
   Each group is one finite list of (null mass, alternative mass,
   score, reciprocal score). Row laws need not be strictly positive.
   A zero score is permitted only at an alternative-null event. -/
namespace Detector

structure Cell where
  p : Rat
  q : Rat
  u : Rat
  v : Rat
  hp : 0 ≤ p
  hq : 0 ≤ q
  hu : 0 ≤ u
  hv : 0 ≤ v
  ok : q = 0 ∨ u*v = 1

abbrev Group := List Cell
abbrev Panel := List Group

def total (f : Cell → Rat) : Group → Rat
  | [] => 0
  | x::xs => f x + total f xs

def A : Panel → Rat
  | [] => 1
  | g::gs => total (fun x => x.p*x.u) g * A gs

def B : Panel → Rat
  | [] => 1
  | g::gs => total (fun x => x.q*x.v) g * B gs

def cut (a t r : Rat) := if a ≤ t*r then 1 else t*r/a

def size (a t r : Rat) : Panel → Rat
  | [] => cut a t r
  | g::gs => total (fun x => x.p * size a t (r*x.u) gs) g

def miss (a t r : Rat) : Panel → Rat
  | [] => 1-cut a t r
  | g::gs => total (fun x => x.q * miss a t (r*x.u) gs) g

theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have l : 0 ≤ -x := by grind
  have := Rat.mul_nonneg l l
  grind

theorem valid (a t r : Rat) (ha : 0 < a) (ht : 0 < t) (hr : 0 ≤ r) :
    0 ≤ cut a t r ∧ cut a t r ≤ 1 ∧ a*cut a t r ≤ t*r := by
  have h := Rat.mul_nonneg (show 0 ≤ t by grind) hr
  have e : a*(t*r/a) = t*r := by grind
  unfold cut
  split
  · grind
  · have p := Rat.le_of_mul_le_mul_left (show a*0 ≤ a*(t*r/a) by grind) ha
    have q := Rat.le_of_mul_le_mul_left (show a*(t*r/a) ≤ a*1 by grind) ha
    grind

theorem envelope (a t r s : Rat) (ha : 0 < a) (_ht : 0 < t)
    (hs : 0 ≤ s) (he : r*s = 1) :
    4*t*(1-cut a t r) ≤ a*s := by
  have e : a*(t*r/a) = t*r := by grind
  have h := Rat.mul_nonneg (show 0 ≤ a by grind) hs
  unfold cut
  split
  · grind
  · have k := Rat.mul_nonneg (sq (a-2*t*r)) hs
    have l := congrArg (fun w => 4*t*w) e
    have m := congrArg (fun w => (4*t*t*r-4*t*a)*w) he
    apply Rat.le_of_mul_le_mul_left _ ha
    grind

theorem totalBound (f g : Cell → Rat) (c d : Rat) (xs : Group)
    (h : ∀ x, c*f x ≤ d*g x) : c*total f xs ≤ d*total g xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    have := h x
    rw [total,total]
    grind

theorem nullBound (a t r : Rat) (gs : Panel) (ha : 0 < a) (ht : 0 < t)
    (hr : 0 ≤ r) : a*size a t r gs ≤ t*r*A gs := by
  induction gs generalizing r with
  | nil =>
    have := valid a t r ha ht hr
    rw [size,A]
    grind
  | cons g gs ih =>
    rw [size,A]
    have step (x : Cell) :
        a*(x.p*size a t (r*x.u) gs) ≤ t*r*A gs*(x.p*x.u) := by
      have := Rat.mul_le_mul_of_nonneg_left (ih (r*x.u) (Rat.mul_nonneg hr x.hu)) x.hp
      grind
    have := totalBound _ _ _ _ g step
    grind

theorem altBound (a t r s : Rat) (gs : Panel) (ha : 0 < a) (ht : 0 < t)
    (hs : 0 ≤ s) (he : r*s = 1) :
    4*t*miss a t r gs ≤ a*s*B gs := by
  induction gs generalizing r s with
  | nil =>
    have := envelope a t r s ha ht hs he
    rw [miss,B]
    grind
  | cons g gs ih =>
    rw [miss,B]
    have step (x : Cell) :
        4*t*(x.q*miss a t (r*x.u) gs) ≤ a*s*B gs*(x.q*x.v) := by
      cases x.ok with
      | inl h => rw [h]; grind
      | inr h =>
        have j : r*x.u*(s*x.v) = 1 := by
          rw [show r*x.u*(s*x.v) = (r*s)*(x.u*x.v) by grind, he, h]
          grind
        have := Rat.mul_le_mul_of_nonneg_left
          (ih (r*x.u) (s*x.v) (Rat.mul_nonneg hs x.hv) j) x.hq
        grind
    have := totalBound _ _ _ _ g step
    grind

theorem level (a b t : Rat) (gs : Panel)
    (ha : 0 < a) (ht : 0 < t) (h0 : A gs ≤ a) (h1 : B gs ≤ b) :
    size a t 1 gs ≤ t ∧ 4*t*miss a t 1 gs ≤ a*b := by
  have p := nullBound a t 1 gs ha ht (by grind)
  have q := altBound a t 1 1 gs ha ht (by grind) (by grind)
  have k := Rat.mul_le_mul_of_nonneg_left h0 (show 0 ≤ t by grind)
  have l := Rat.mul_le_mul_of_nonneg_left h1 (show 0 ≤ a by grind)
  constructor
  · apply Rat.le_of_mul_le_mul_left _ ha
    grind
  · grind

theorem balanced (a b h : Rat) (gs : Panel)
    (ha : 0 < a) (hh : 0 < h) (h0 : A gs ≤ a) (h1 : B gs ≤ b) (root : a*b ≤ h*h) :
    size a (h/2) 1 gs ≤ h/2 ∧ miss a (h/2) 1 gs ≤ h/2 := by
  have t := level a b (h/2) gs ha (by grind) h0 h1
  refine ⟨t.1, ?_⟩
  apply Rat.le_of_mul_le_mul_left _ hh
  grind

#print axioms valid
#print axioms level
#print axioms balanced
end Detector
