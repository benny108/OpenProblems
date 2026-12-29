import Triple

/-! Exact risk in a single group of three heterogeneous comparisons.
    Proof over Rat for the reduced independent-sign experiment. The lower
    bound allows every randomized decision on the eight sign outcomes. -/
namespace Folded.ThreeRisk

abbrev Test := Int → Int → Int → Rat
def legal (f : Test) :=
  ∀ x y z : Int, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) →
    0 ≤ f x y z ∧ f x y z ≤ 1

structure Admissible (h u d b : Rat) : Prop where
  hp : 0 < h
  hu : h ≤ u
  top : u ≤ 1
  dp : 0 < d
  dt : d ≤ 1
  bp : 0 < b
  bu : b ≤ u

def positive (fixed : Bool) (d b x y z : Rat) :=
  d ≤ x ∧ x ≤ 1 ∧ b ≤ y ∧ y ≤ 1 ∧ b ≤ z ∧ z ≤ 1 ∧
  (fixed = true → x = d ∧ y = b ∧ z = b)

def size (h u : Rat) (f : Test) (s : Rat) :=
  ∀ x y z, cap x h → cap y u → cap z u → eval3 x y z f ≤ s

def miss (fixed : Bool) (d b : Rat) (f : Test) (t : Rat) :=
  ∀ x y z, (positive fixed d b x y z ∨ positive fixed d b (-x) (-y) (-z)) →
    1 - eval3 x y z f ≤ t

def controls (fixed : Bool) (h u d b : Rat) (f : Test) (s t : Rat) :=
  legal f ∧ size h u f s ∧ miss fixed d b f t

def minimax (fixed : Bool) (h u d b v : Rat) :=
  (∃ f s t, controls fixed h u d b f s t ∧ s+t = v) ∧
   ∀ f s t, controls fixed h u d b f s t → v ≤ s+t

def slope (fixed : Bool) (h u d b : Rat) :=
  if fixed then h/u else min (h/u) (2*d/(1+b))

def gain (h u d b k : Rat) := 2*d*b-2*h*u+k*(u^2-b^2)
def risk (h u d b k : Rat) := 1 - max (gain h u d b k) 0 / 4

def score (k x y z : Rat) := x*(y+z)-k*y*z
def decision (k : Rat) : Test := fun x y z => (score k x y z+2+k)/4

variable {h u d b k : Rat} {fixed : Bool}

theorem law (k x y z : Rat) :
    eval3 x y z (decision k) = (score k x y z + 2 + k)/4 := by
  unfold eval3 decision score toss
  simp
  grind

theorem bounded (kl : 0 ≤ k) (kr : k ≤ 1) : legal (decision k) := by
  intro x y z hx hy hz
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    simp [decision,score] <;> grind

theorem slopeSpec (p : Admissible h u d b) (fixed : Bool) :
    let k := slope fixed h u d b
    0 ≤ k ∧ k ≤ 1 ∧ k*u ≤ h ∧ (fixed = true ∨ k*(1+b) ≤ 2*d) := by
  obtain ⟨hp,hu,ut,dp,dt,bp,bu⟩ := p
  have up : 0 < u := by grind
  have vp : 0 < 1+b := by grind
  have a : h/u*u = h := Rat.div_mul_cancel (by grind)
  have c : 2*d/(1+b)*(1+b) = 2*d := Rat.div_mul_cancel (by grind)
  have e : 0 ≤ h/u := Rat.le_of_mul_le_mul_right (by grind) up
  have j : h/u ≤ 1 := Rat.le_of_mul_le_mul_right (by grind) up
  have l : 0 ≤ 2*d/(1+b) := Rat.le_of_mul_le_mul_right (by grind) vp
  cases fixed
  · simp only [slope,Bool.false_eq_true,ite_false,Rat.min_def]
    split
    · next eq =>
      have := Rat.mul_le_mul_of_nonneg_right eq (show 0 ≤ 1+b by grind)
      grind
    · next eq =>
      have := Rat.mul_le_mul_of_nonneg_right (show 2*d/(1+b) ≤ h/u by grind)
        (show 0 ≤ u by grind)
      grind
  · simp only [slope,ite_true]
    grind

theorem nullScore (kl : 0 ≤ k) (kh : k*u ≤ h) {x y z : Rat}
    (hx : cap x h) (hy : cap y u) (hz : cap z u) :
    score k x y z ≤ 2*h*u-k*u^2 := by
  unfold cap at *
  unfold score
  by_cases s : 0 ≤ y+z
  · have a := Rat.mul_nonneg (show 0 ≤ h-x by grind) s
    have m := Rat.mul_nonneg (show 0 ≤ h-k*u by grind) (show 0 ≤ 2*u-y-z by grind)
    have n := Rat.mul_nonneg kl (Rat.mul_nonneg (show 0 ≤ u-y by grind) (show 0 ≤ u-z by grind))
    grind
  have a := Rat.mul_nonneg (show 0 ≤ h+x by grind) (show 0 ≤ -(y+z) by grind)
  have m := Rat.mul_nonneg (show 0 ≤ h-k*u by grind) (show 0 ≤ 2*u+y+z by grind)
  have n := Rat.mul_nonneg kl (Rat.mul_nonneg (show 0 ≤ u+y by grind) (show 0 ≤ u+z by grind))
  grind

theorem positiveScore (bp : 0 < b) (kl : 0 ≤ k) (kd : fixed = true ∨ k*(1+b) ≤ 2*d)
    {x y z : Rat} (a : positive fixed d b x y z) :
    2*d*b-k*b^2 ≤ score k x y z := by
  obtain ⟨dx,xt,by',yt,bz,zt,e⟩ := a
  unfold score
  rcases kd with v | v
  · obtain ⟨rfl,rfl,rfl⟩ := e v
    grind
  have a := Rat.mul_nonneg (show 0 ≤ x-d by grind) (show 0 ≤ y+z by grind)
  have m := Rat.mul_nonneg (show 0 ≤ 2*d-k*(1+b) by grind) (show 0 ≤ y+z-2*b by grind)
  have n := Rat.mul_nonneg kl (Rat.mul_nonneg (show 0 ≤ y-b by grind) (show 0 ≤ 1-z by grind))
  have l := Rat.mul_nonneg kl (Rat.mul_nonneg (show 0 ≤ z-b by grind) (show 0 ≤ 1-y by grind))
  grind

theorem achieved (p : Admissible h u d b) (fixed : Bool) :
    ∃ f s t, controls fixed h u d b f s t ∧ s+t = risk h u d b (slope fixed h u d b) := by
  let k := slope fixed h u d b
  obtain ⟨kl,kr,kh,kd⟩ := slopeSpec p fixed
  by_cases pos : 0 ≤ gain h u d b k
  · refine ⟨decision k,(2*h*u-k*u^2+2+k)/4,1-(2*d*b-k*b^2+2+k)/4,
      ⟨bounded kl kr,?_,?_⟩,?_⟩
    · intro x y z a b' c
      have m := nullScore kl kh a b' c
      rw [law]
      unfold k at *
      grind
    · intro x y z e
      rw [law]
      rcases e with v|v
      · have := positiveScore p.bp kl kd v
        unfold k at *
        grind
      · have := positiveScore p.bp kl kd v
        unfold k at *
        unfold score at *
        grind
    · change _ = risk h u d b k
      unfold risk
      rw [Rat.max_def]
      unfold gain at *
      grind
  refine ⟨fun _ _ _ => 0,0,1,⟨?_,?_,?_⟩,?_⟩
  · intro _ _ _ _ _ _; grind
  · intro x y z _ _ _; unfold eval3 toss; grind
  · intro x y z _; unfold eval3 toss; grind
  · change _ = risk h u d b k
    unfold risk
    rw [Rat.max_def]
    grind

/- Average a rule over the common sign and the exchange of the last two
   coordinates. Its expectation then has only two nonconstant coefficients. -/
def intercept (f : Test) := eval3 0 0 0 f
def cross (f : Test) :=
  (f 1 1 1 + f (-1) (-1) (-1) - f 1 (-1) (-1) - f (-1) 1 1)/4
def within (f : Test) := mix3 0 1 1 f - intercept f
def mean (f : Test) (m r : Rat) := intercept f + cross f*m + within f*r

theorem crossLe {f : Test} (ok : legal f) : cross f ≤ 1/2 := by
  have p : (1:Int) = 1 ∨ (1:Int) = -1 := Or.inl rfl
  have n : (-1:Int) = 1 ∨ (-1:Int) = -1 := Or.inr rfl
  have a := ok _ _ _ p p p
  have b := ok _ _ _ n n n
  have c := ok _ _ _ p n n
  have d := ok _ _ _ n p p
  unfold cross
  grind

set_option maxHeartbeats 1200000 in
theorem moments (f : Test) (x y z : Rat) :
    (mix3 x y z f + mix3 x z y f)/2 = mean f (x*(y+z)/2) (y*z) := by
  unfold mean within cross intercept mix3 eval3 toss
  grind

theorem diagonal (f : Test) (x y : Rat) :
    mix3 x y y f = mean f (x*y) (y^2) := by
  have e := moments f x y y
  rw [show x*(y+y)/2 = x*y by grind,show y*y = y^2 by grind] at e
  grind

/- Interpolate only in the second moment r. The endpoint argument also
   works for a collapsed interval and avoids dividing by 1-b² when b=1. -/
theorem lineUpper (f : Test) (m k lo hi r s : Rat)
    (left : mean f (m+k*lo) lo ≤ s) (right : mean f (m+k*hi) hi ≤ s)
    (l : lo ≤ r) (u : r ≤ hi) : mean f (m+k*r) r ≤ s := by
  unfold mean at *
  by_cases c : 0 ≤ cross f*k+within f
  · have := Rat.mul_nonneg c (show 0 ≤ hi-r by grind)
    grind
  have := Rat.mul_nonneg (show 0 ≤ -(cross f*k+within f) by grind) (show 0 ≤ r-lo by grind)
  grind

theorem lineLower (f : Test) (m k lo hi r s : Rat)
    (left : s ≤ mean f (m+k*lo) lo) (right : s ≤ mean f (m+k*hi) hi)
    (l : lo ≤ r) (u : r ≤ hi) : s ≤ mean f (m+k*r) r := by
  unfold mean at *
  by_cases c : 0 ≤ cross f*k+within f
  · have := Rat.mul_nonneg c (show 0 ≤ r-lo by grind)
    grind
  have := Rat.mul_nonneg (show 0 ≤ -(cross f*k+within f) by grind) (show 0 ≤ hi-r by grind)
  grind

variable {s t r : Rat} {f : Test}

theorem symNull (hs : size h u f s) {x y z : Rat}
    (hx : cap x h) (hy : cap y u) (hz : cap z u) :
    mean f (x*(y+z)/2) (y*z) ≤ s := by
  have mx : cap (-x) h := by unfold cap at hx ⊢; grind
  have my : cap (-y) u := by unfold cap at hy ⊢; grind
  have mz : cap (-z) u := by unfold cap at hz ⊢; grind
  have a := hs _ _ _ hx hy hz
  have b := hs _ _ _ mx my mz
  have c := hs _ _ _ hx hz hy
  have d := hs _ _ _ mx mz my
  rw [← moments]
  unfold mix3
  grind

theorem nullLine (p : Admissible h u d b) (hs : size h u f s)
    (lr : 0 ≤ r) (ur : r ≤ u^2) {x g : Rat} (hx : cap x h) (hg : g*u=x) :
    mean f (x*u+g*(r-u^2)/2) r ≤ s := by
  have cu : cap u u := by have := p.hp; have := p.hu; have := p.top; unfold cap; grind
  have nu : cap (-u) u := by unfold cap at cu ⊢; grind
  have l := symNull hs hx cu nu
  have a := symNull hs hx cu cu
  have eq : g*u^2 = x*u := by rw [← hg]; grind
  rw [show x*u+g*(r-u^2)/2 = (x*u-g*u^2/2)+(g/2)*r by grind]
  apply lineUpper f _ _ (-(u^2)) (u^2) r s _ _ (by grind) ur
  · rw [show x*u-g*u^2/2+g/2*(-(u^2)) = x*(u+ -u)/2 by grind,
        show -(u^2) = u * -u by grind]
    exact l
  rw [show x*u-g*u^2/2+g/2*u^2 = x*(u+u)/2 by grind,show u^2 = u*u by grind]
  exact a

theorem symAlt (ht : miss fixed d b f t) {x y : Rat} (p : positive fixed d b x y y) :
    1-t ≤ mean f (x*y) (y^2) := by
  have a := ht _ _ _ (.inl p)
  have c := ht (-x) (-y) (-y) (Or.inr (by simp [p]))
  rw [← diagonal]
  unfold mix3
  grind

theorem lowEnd (p : Admissible h u d b) (ht : miss fixed d b f t) :
    1-t ≤ mean f (d*b) (b^2) := by
  have := p.dt
  have := p.bu
  have := p.top
  exact symAlt ht (by unfold positive; grind)

theorem altLine (p : Admissible h u d b) (ht : miss false d b f t)
    (lr : b^2 ≤ r) (ur : r ≤ 1) (eq : k*(1+b)=2*d) :
    1-t ≤ mean f (d*b+k*(r-b^2)/2) r := by
  have a := lowEnd p ht
  have q : positive false d b d 1 1 := by
    have := p.dt
    have := p.bu
    have := p.top
    unfold positive
    grind
  have c := symAlt ht q
  have m : k*(1-b^2)=2*d*(1-b) := by
    have z := congrArg (fun x => x*(1-b)) eq
    grind
  rw [show d*b+k*(r-b^2)/2 = (d*b-k*b^2/2)+(k/2)*r by grind]
  apply lineLower f _ _ (b^2) 1 r (1-t) _ _ lr ur
  · rw [show d*b-k*b^2/2+k/2*b^2 = d*b by grind]
    exact a
  rw [show d*b-k*b^2/2+k/2*1 = d*1 by grind,show (1:Rat) = 1^2 by grind]
  exact c

theorem compareAt (ok : legal f) {m w g : Rat}
    (a : mean f 0 r ≤ s) (c : mean f w r ≤ s) (v : 1-t ≤ mean f m r)
    (nonneg : 0 ≤ m) (gap : 2*(m-w) = g) :
    1-max g 0/4 ≤ s+t := by
  have e := crossLe ok
  unfold mean at a c v
  rw [Rat.max_def]
  by_cases z : 0 ≤ cross f
  · by_cases small : m ≤ w
    · have := Rat.mul_nonneg z (show 0 ≤ w-m by grind)
      grind
    have := Rat.mul_nonneg (show 0 ≤ 1/2-cross f by grind) (show 0 ≤ m-w by grind)
    grind
  have := Rat.mul_nonneg (show 0 ≤ -cross f by grind) nonneg
  grind

theorem squareOrder (p : Admissible h u d b) : 0 ≤ b^2 ∧ b^2 ≤ u^2 ∧ u^2 ≤ 1 := by
  have bp := p.bp
  have bu := p.bu
  have ut := p.top
  have a := Rat.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ b by grind)
  have c := Rat.mul_nonneg (show 0 ≤ u-b by grind) (show 0 ≤ u+b by grind)
  have d := Rat.mul_nonneg (show 0 ≤ 1-u by grind) (show 0 ≤ 1+u by grind)
  grind

theorem zeroLine (p : Admissible h u d b) (hs : size h u f s) (lr : 0 ≤ r)
    (ur : r ≤ u^2) : mean f 0 r ≤ s := by
  have hp := p.hp
  have hu := p.hu
  have ut := p.top
  have e := nullLine p hs lr ur (x:=0) (g:=0) (by unfold cap; grind) (by grind)
  rw [show (0:Rat)*u + 0*(r-u^2)/2 = 0 by grind] at e
  exact e

theorem boundary (p : Admissible h u d b) (hs : size h u f s) (lr : 0 ≤ r)
    (ur : r ≤ u^2) : mean f (h*u+h/u*(r-u^2)/2) r ≤ s := by
  have hp := p.hp
  have hu := p.hu
  have ut := p.top
  exact nullLine p hs lr ur (by unfold cap; grind) (Rat.div_mul_cancel (by grind))

theorem capRegime (p : Admissible h u d b) (e : controls fixed h u d b f s t) :
    risk h u d b (h/u) ≤ s+t := by
  obtain ⟨ok,hs,ht⟩ := e
  obtain ⟨lr,ur,_⟩ := squareOrder p
  have dp := p.dp
  have bp := p.bp
  exact compareAt ok (zeroLine p hs lr ur) (boundary p hs lr ur) (lowEnd p ht)
    (Rat.mul_nonneg (by grind) (by grind)) (by unfold gain; grind)

theorem targetRegime (p : Admissible h u d b) (e : controls false h u d b f s t) :
    risk h u d b (2*d/(1+b)) ≤ s+t := by
  obtain ⟨ok,hs,ht⟩ := e
  obtain ⟨bl,bu,ut⟩ := squareOrder p
  have dp := p.dp
  have bp := p.bp
  have up : 0 ≤ u^2 := by grind
  have eq : 2*d/(1+b)*(1+b) = 2*d := Rat.div_mul_cancel (by grind)
  have kp : 0 ≤ 2*d/(1+b) :=
    Rat.le_of_mul_le_mul_right (by grind) (show 0 < 1+b by grind)
  have a := Rat.mul_nonneg (show 0 ≤ d by grind) (show 0 ≤ b by grind)
  have c := Rat.mul_nonneg kp (show 0 ≤ u^2-b^2 by grind)
  exact compareAt ok (zeroLine p hs up Rat.le_refl) (boundary p hs up Rat.le_refl)
    (altLine p ht bu ut eq) (by grind) (by unfold gain; grind)

theorem optimal (p : Admissible h u d b) (fixed : Bool) :
    minimax fixed h u d b (risk h u d b (slope fixed h u d b)) := by
  refine ⟨achieved p fixed, ?_⟩
  intro f s t e
  cases fixed
  · simp only [slope,Bool.false_eq_true,ite_false,Rat.min_def]
    split
    · exact capRegime p e
    · exact targetRegime p e
  · exact capRegime p e

/-- The two closed forms stated in Theorem 6. -/
theorem both (p : Admissible h u d b) :
    minimax false h u d b
      (1-max (2*d*b-2*h*u+min (h/u) (2*d/(1+b))*(u^2-b^2)) 0/4) ∧
    minimax true h u d b (1-max (2*d*b-2*h*u+h/u*(u^2-b^2)) 0/4) :=
  ⟨optimal p false, optimal p true⟩

#print axioms both
end Folded.ThreeRisk
