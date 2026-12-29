import Init

/- Appendix N. Local rational inequalities for both state bounds.
   Widths in the paper count distinct states after a compression. -/
namespace Width

-- On a monotone block, orient the coordinate so the function increases.
-- l is the block length, u the distance from the lower endpoint.
-- d is the end-to-end change, e is the change up to u.
theorem band (m s h l u d e b : Rat)
    (hs : 0 ≤ s) (hul : u ≤ l)
    (hd : m*l ≤ d) (dh : d ≤ s*h)
    (he : m*u ≤ e) (he' : e ≤ (1+s)*m*u)
    (hb : m*u ≤ b) (hb' : b ≤ (1+s)*m*u) (hm : 0 ≤ m) :
    e-b ≤ s*s*h ∧ b-e ≤ s*s*h := by
  have a := Rat.mul_nonneg hm (show 0 ≤ l-u by grind)
  have z := Rat.mul_nonneg hs (show 0 ≤ s*h-m*u by grind)
  grind

-- Recover the interval bounds on the change b of the chord itself.
theorem secant (m s l u d b : Rat)
    (hl : 0 < l) (hu : 0 ≤ u)
    (hd : m*l ≤ d) (hd' : d ≤ (1+s)*m*l)
    (inter : l*b = u*d) : m*u ≤ b ∧ b ≤ (1+s)*m*u := by
  have a := Rat.mul_nonneg hu (show 0 ≤ d-m*l by grind)
  have z := Rat.mul_nonneg hu (show 0 ≤ (1+s)*m*l-d by grind)
  constructor
  · apply Rat.le_of_mul_le_mul_left _ hl
    grind
  · apply Rat.le_of_mul_le_mul_left _ hl
    grind

def plus : List Rat → Rat
  | [] => 1
  | x::xs => (1+x)*plus xs

def minus : List Rat → Rat
  | [] => 1
  | x::xs => (1-x)*minus xs

def mass : List Rat → Rat
  | [] => 0
  | x::xs => x+mass xs

theorem tail (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ mass xs ∧ 2 ≤ plus xs + minus xs ∧
    0 ≤ plus xs - minus xs ∧
    plus xs - minus xs ≤ mass xs * (plus xs + minus xs) := by
  induction xs with
  | nil => simp only [plus, minus, mass]; grind
  | cons x xs ih =>
    obtain ⟨a,b,c,d⟩ := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    have e := Rat.mul_nonneg hx c
    have f := Rat.mul_nonneg hx (show 0 ≤ plus xs + minus xs by grind)
    have g := Rat.mul_nonneg (show 0 ≤ x+mass xs by grind) e
    simp only [plus, minus, mass]
    grind

theorem prefixBound (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    1-mass xs ≤ minus xs := by
  induction xs with
  | nil => simp only [mass,minus]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have g := ih (fun y hy => h y (by simp [hy]))
    have e := (tail xs (fun y hy => (h y (by simp [hy])).1)).1
    have a := Rat.mul_nonneg hx.1 e
    have b := Rat.mul_nonneg (show 0 ≤ 1-x by grind)
      (show 0 ≤ minus xs - (1-mass xs) by grind)
    simp only [minus,mass]
    grind

-- Consecutive binary words have a common prefix of weight p.
-- w is the uniform null mass 1/N and x minus the tail sum is w/4.
theorem carry (xs : List Rat) (x p w : Rat)
    (h : ∀ y ∈ xs, 0 ≤ y) (hp : 3 ≤ 4*p)
    (hw : 0 ≤ w) (gap : 4*(x-mass xs) = w) :
    3*w ≤ 8*(p*(1+x)*minus xs - p*(1-x)*plus xs) := by
  obtain ⟨_,b,_,d⟩ := tail xs h
  have a := Rat.mul_nonneg hw (show 0 ≤ plus xs+minus xs-2 by grind)
  have j := congrArg (fun t => t*(plus xs+minus xs)) gap
  have c : w ≤ 2*((1+x)*minus xs - (1-x)*plus xs) := by grind
  have e := Rat.mul_nonneg (show 0 ≤ p by grind)
    (show 0 ≤ 2*((1+x)*minus xs - (1-x)*plus xs)-w by grind)
  have f := Rat.mul_nonneg hw (show 0 ≤ 4*p-3 by grind)
  grind

-- The compressed envelope would be affine between the two side midpoints.
theorem corner (w a b z left right mid : Rat) (hw : 0 < w)
    (gap : 3*w ≤ 8*(a-b))
    (hl : 2*left ≤ 2*z-w*a) (hr : 2*right ≤ 2*z+w*b)
    (affine : 2*mid = left+right) :
    w*w < 16*(z-mid) := by
  have e := Rat.mul_nonneg (show 0 ≤ w by grind)
    (show 0 ≤ 8*(a-b)-3*w by grind)
  have f := Rat.mul_pos hw hw
  grind

#print axioms band
#print axioms secant
#print axioms tail
#print axioms prefixBound
#print axioms carry
#print axioms corner
end Width
