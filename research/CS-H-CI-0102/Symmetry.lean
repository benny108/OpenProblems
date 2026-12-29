import Init

/- Appendix S. A common hidden fair sign perturbs all coordinates in
   one group. Reweighting many independent hidden signs by an even
   density has a second-order effect on the observed likelihood. -/
namespace Symmetry

abbrev Group := List Rat
abbrev Panel := List Group
def caps (ps : Group) := ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1
def shift (p t : Rat) := p + t*(1-p*p)
def valid (a : Rat) := -1/2 ≤ a ∧ a ≤ 1/2

theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have k : 0 ≤ -x := by grind
  have := Rat.mul_nonneg k k
  grind

theorem admissible {p a : Rat} (hp : 0 ≤ p ∧ p ≤ 1) (ha : valid a) :
    -1 ≤ shift p a ∧ shift p a ≤ 1 ∧ (p = 1 → shift p a = 1) := by
  unfold valid at ha
  have v := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ 1+p by grind)
  have l := Rat.mul_nonneg (show 0 ≤ 1/2+a by grind) v
  have u := Rat.mul_nonneg (show 0 ≤ 1/2-a by grind) v
  have := sq (1-p)
  unfold shift; grind

def prob (p : Rat) (z : Bool) := if z then (1+p)/2 else (1-p)/2
def sign (z : Bool) : Rat := if z then 1 else -1
def factor (p a : Rat) (z : Bool) := 1+a*(sign z-p)

-- No division by a potentially zero mass at p = 1.
theorem factorLaw (p a : Rat) (z : Bool) :
    prob (shift p a) z = prob p z * factor p a z := by
  cases z <;> simp only [prob,shift,factor,sign,↓reduceIte,Bool.false_eq_true] <;> grind

theorem positiveFactor {p a : Rat} (hp : 0 ≤ p ∧ p ≤ 1) (ha : valid a) (z : Bool) :
    0 ≤ factor p a z := by
  unfold valid at ha
  have h : -2 ≤ sign z-p ∧ sign z-p ≤ 2 := by
    cases z <;> simp [sign] <;> grind
  have l := Rat.mul_nonneg (show 0 ≤ 2+(sign z-p) by grind) (show 0 ≤ 1/2+a by grind)
  have u := Rat.mul_nonneg (show 0 ≤ 2-(sign z-p) by grind) (show 0 ≤ 1/2-a by grind)
  unfold factor; grind

-- For two coordinates, averaging over group reversal preserves only
-- the product of means. The comparison needs no square root operation.
def orbit (p q : Rat) (z w : Bool) :=
  (prob p z * prob q w + prob (-p) z * prob (-q) w)/2

theorem two {p q r : Rat} (h : r*r = p*q) (z w : Bool) :
    orbit r r z w = orbit p q z w ∧
    (r+r)*(r+r) ≤ (p+q)*(p+q) ∧
    ∀ t, 2*(shift r t * shift r t) =
      (shift r t + shift r t)*(shift r t + shift r t)/2 := by
  have := sq (p-q)
  cases z <;> cases w <;> simp [orbit,prob] <;> grind

-- Integrate the two likelihood ratios x and y under the base product.
def fold (a : Rat) : Group → Rat → Rat → (Rat → Rat → Rat) → Rat
  | [],x,y,f => f x y
  | p::ps,x,y,f =>
    prob p true * fold a ps (x*factor p a true) (y*factor p (-a) true) f +
    prob p false * fold a ps (x*factor p a false) (y*factor p (-a) false) f

def moment (a : Rat) : Group → Rat
  | [] => 1
  | p::ps => (1+a*a*(1-p*p))*moment a ps

def quadratic (l r s t b x y : Rat) := l*x*x+r*y*y+s*x+t*y+b

theorem integrate (ps : Group) (a x y l r s t b : Rat) :
    fold a ps x y (quadratic l r s t b) =
    moment a ps*(l*x*x+r*y*y)+s*x+t*y+b := by
  induction ps generalizing x y with
  | nil => simp only [fold,quadratic,moment]; grind
  | cons p ps ih =>
    rw [fold,ih,ih,moment]
    simp [prob,factor,sign]
    grind

theorem mono (ps : Group) (a x y : Rat) (hc : caps ps) (ha : valid a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (f g : Rat → Rat → Rat)
    (le : ∀ u v, 0 ≤ u → 0 ≤ v → f u v ≤ g u v) :
    fold a ps x y f ≤ fold a ps x y g := by
  induction ps generalizing x y with
  | nil => exact le x y hx hy
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hc
    have e (z : Bool) :=
      Rat.mul_le_mul_of_nonneg_left
        (ih _ _ ht (Rat.mul_nonneg hx (positiveFactor hp ha z))
          (Rat.mul_nonneg hy (positiveFactor hp (show valid (-a) by unfold valid at *; grind) z)))
        (show 0 ≤ prob p z by cases z <;> simp [prob] <;> grind)
    have := e true
    have := e false
    rw [fold,fold]
    grind

def scale (a : Rat) (ps : Group) := (ps.length:Rat)*a*a

theorem scalePos (a : Rat) (ps : Group) : 0 ≤ scale a ps := by
  have := Rat.mul_nonneg (show 0 ≤ (ps.length:Rat) by grind) (sq a)
  unfold scale; grind

theorem scaleStep (a p : Rat) (ps : Group) : scale a (p::ps) = scale a ps+a*a := by
  unfold scale; rw [List.length_cons]; grind

theorem smallMoment (a : Rat) (ps : Group) (hc : caps ps) (sm : scale a ps ≤ 1/2) :
    moment a ps ≤ 1+2*scale a ps := by
  induction ps with
  | nil => simp [moment,scale]; grind
  | cons p ps ih =>
    rw [scaleStep] at sm ⊢
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hc
    have n := sq a
    have z := scalePos a ps
    have v := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ 1+p by grind)
    have y := Rat.mul_nonneg n v
    have k := Rat.mul_le_mul_of_nonneg_left (ih ht (by grind))
      (show 0 ≤ 1+a*a*(1-p*p) by grind)
    have r := Rat.mul_nonneg (Rat.mul_nonneg n (sq p)) (show 0 ≤ 1+2*scale a ps by grind)
    have t := Rat.mul_nonneg n (show 0 ≤ 1-2*scale a ps by grind)
    rw [moment]; grind

def mass (x y : Rat) := (x+y)/2
def post (x y : Rat) := if x+y = 0 then 0 else (x-y)/(x+y)

theorem bayes {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mass x y * post x y = (x-y)/2 ∧ -1 ≤ post x y ∧ post x y ≤ 1 := by
  unfold mass post
  split
  · grind
  next h =>
    have e : ((x-y)/(x+y))*(x+y) = x-y := Rat.div_mul_cancel h
    have p : 0 < x+y := by grind
    exact ⟨by grind, Rat.le_of_mul_le_mul_left (by grind) p,
      Rat.le_of_mul_le_mul_left (by grind) p⟩

theorem variance {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mass x y * post x y * post x y ≤ (x-1)*(x-1)+(y-1)*(y-1) := by
  obtain ⟨e,l,u⟩ := bayes hx hy
  have m : 0 ≤ mass x y := by unfold mass; grind
  by_cases h : 1/2 ≤ mass x y
  · have w := Rat.mul_nonneg (show 0 ≤ 2*mass x y-1 by grind)
      (Rat.mul_nonneg m (sq (post x y)))
    have v := congrArg (fun z : Rat => z*z) e
    have := sq (mass x y-1)
    unfold mass at *; grind
  · have w := Rat.mul_nonneg m (Rat.mul_nonneg (show 0 ≤ 1-post x y by grind)
        (show 0 ≤ 1+post x y by grind))
    have v := Rat.mul_nonneg (show 0 ≤ 1-2*mass x y by grind) (show 0 ≤ 2-mass x y by grind)
    have := sq (x-y)
    unfold mass at *; grind

def mix (a : Rat) (ps : Group) (f : Rat → Rat) :=
  fold a ps 1 1 (fun x y => mass x y * f (post x y))

theorem rowBound {ps : Group} {a q : Rat} (hc : caps ps) (ha : valid a)
    (hs : 4*scale a ps ≤ q) (hu : q ≤ 1) (A B : Rat) :
    mix a ps (fun z => (A+z*B)*(A+z*B)) ≤ A*A+q*(B*B) := by
  have v := mono ps a 1 1 hc ha (by decide) (by decide)
    (fun x y => mass x y * ((A+post x y*B)*(A+post x y*B)))
    (quadratic (B*B) (B*B) (A*A/2+A*B-2*B*B) (A*A/2-A*B-2*B*B) (2*B*B))
    (by
      intro x y hx hy
      have e := congrArg (fun z : Rat => z*(A*B)) (bayes hx hy).1
      have k := Rat.mul_le_mul_of_nonneg_right (variance hx hy) (sq B)
      unfold quadratic mass at *
      grind)
  rw [integrate] at v
  have t := smallMoment a ps hc (by grind)
  have w := Rat.mul_le_mul_of_nonneg_right (show 2*(moment a ps-1) ≤ q by grind) (sq B)
  unfold mix
  grind

theorem foldLinear (ps : Group) (a x y c : Rat) (f g : Rat → Rat → Rat) :
    fold a ps x y (fun u v => f u v+c*g u v) =
    fold a ps x y f+c*fold a ps x y g := by
  induction ps generalizing x y with
  | nil => rfl
  | cons p ps ih => rw [fold,ih,ih,fold,fold]; grind

theorem mixLinear (ps : Group) (a c : Rat) (f g : Rat → Rat) :
    mix a ps (fun u => f u+c*g u) = mix a ps f+c*mix a ps g := by
  unfold mix
  rw [← foldLinear]
  congr 1; funext x y; grind

theorem mixMono {ps : Group} {a : Rat} (hc : caps ps) (ha : valid a)
    (f g : Rat → Rat) (le : ∀ r, f r ≤ g r) : mix a ps f ≤ mix a ps g := by
  apply mono ps a 1 1 hc ha (by decide) (by decide)
  intro u v hu hv
  exact Rat.mul_le_mul_of_nonneg_left (le _) (by unfold mass; grind)

abbrev F := List Bool → Rat
def av (f : F) : F := fun bs => (f (true::bs)+f (false::bs))/2
def diff (f : F) : F := fun bs => (f (true::bs)-f (false::bs))/2
def cube : Nat → F → Rat
  | 0,f => f []
  | n+1,f => cube n (av f)
def norm (n : Nat) (f : F) := cube n (fun bs => f bs*f bs)

theorem cubeAdd (n : Nat) (f g : F) :
    cube n (fun bs => f bs+g bs) = cube n f+cube n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [cube,cube,cube,← ih]
    congr 1; funext bs; unfold av; grind

theorem normSucc (n : Nat) (f : F) :
    norm (n+1) f = norm n (av f) + norm n (diff f) := by
  unfold norm
  rw [cube,← cubeAdd]
  congr 1; funext bs; unfold av diff; grind

theorem normPos (n : Nat) (f : F) : 0 ≤ norm n f := by
  induction n generalizing f with
  | zero => exact sq (f [])
  | succ n ih =>
    rw [normSucc]
    have := ih (av f)
    have := ih (diff f)
    grind

def op : List Rat → F → Rat
  | [],f => f []
  | r::rs,f => op rs (av f)+r*op rs (diff f)
def out (a : Rat) : Panel → (List Rat → Rat) → Rat
  | [],f => f []
  | ps::gs,f => out a gs (fun rs => mix a ps (fun r => f (r::rs)))
def energy (a : Rat) (gs : Panel) (f : F) :=
  out a gs (fun rs => op rs f*op rs f)
def good (a q : Rat) (gs : Panel) :=
  ∀ ps ∈ gs, caps ps ∧ 4*scale a ps ≤ q

theorem outLinear (gs : Panel) (a c : Rat) (f g : List Rat → Rat) :
    out a gs (fun rs => f rs+c*g rs) = out a gs f+c*out a gs g := by
  induction gs generalizing f g with
  | nil => rfl
  | cons ps gs ih =>
    rw [out,out,out,← ih]
    congr 1; funext rs; exact mixLinear ps a c (fun r => f (r::rs)) (fun r => g (r::rs))

theorem outMono {gs : Panel} {a q : Rat} (hc : good a q gs) (ha : valid a)
    (f g : List Rat → Rat) (le : ∀ rs, f rs ≤ g rs) : out a gs f ≤ out a gs g := by
  induction gs generalizing f g with
  | nil => exact le []
  | cons ps gs ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hc
    rw [out,out]
    apply ih ht
    intro rs
    exact mixMono hp.1 ha _ _ (fun r => le (r::rs))

theorem step {gs : Panel} {ps : Group} {a q : Rat} (hc : good a q (ps::gs))
    (ha : valid a) (hu : q ≤ 1) (f : F) :
    energy a (ps::gs) f ≤ energy a gs (av f)+q*energy a gs (diff f) := by
  obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hc
  unfold energy
  rw [out,← outLinear]
  apply outMono ht ha
  intro rs
  exact rowBound hp.1 ha hp.2 hu (op rs (av f)) (op rs (diff f))

theorem contraction {gs : Panel} {a q : Rat} (hc : good a q gs)
    (ha : valid a) (hl : 0 ≤ q) (hu : q ≤ 1) (f : F) :
    energy a gs f ≤ norm gs.length f := by
  induction gs generalizing f with
  | nil => exact Rat.le_refl
  | cons ps gs ih =>
    have ht := (List.forall_mem_cons.mp hc).2
    have h := step hc ha hu f
    have e := ih ht (av f)
    have d := Rat.mul_le_mul_of_nonneg_left (ih ht (diff f)) hl
    have k := Rat.mul_le_mul_of_nonneg_right hu (normPos gs.length (diff f))
    rw [List.length_cons,normSucc]; grind

theorem centered {gs : Panel} {a q : Rat} (hc : good a q gs)
    (ha : valid a) (hl : 0 ≤ q) (hu : q ≤ 1) (f : F) (hz : cube gs.length f = 0) :
    energy a gs f ≤ q*norm gs.length f := by
  induction gs generalizing f with
  | nil =>
    change f [] = 0 at hz
    change f []*f [] ≤ q*(f []*f [])
    rw [hz]; grind
  | cons ps gs ih =>
    have ht := (List.forall_mem_cons.mp hc).2
    have h := step hc ha hu f
    have e := ih ht (av f) hz
    have d := Rat.mul_le_mul_of_nonneg_left (contraction ht ha hl hu (diff f)) hl
    rw [List.length_cons,normSucc]; grind

def evenF (f : F) := ∀ bs : List Bool, f (bs.map Bool.not) = f bs
def oddF (f : F) := ∀ bs : List Bool, f (bs.map Bool.not) = -f bs

theorem oddZero (n : Nat) (f : F) (ho : oddF f) : cube n f = 0 := by
  induction n generalizing f with
  | zero =>
    have h := ho []
    simp only [List.map_nil] at h
    rw [cube]; grind
  | succ n ih =>
    rw [cube]; apply ih; intro bs
    have u := ho (true::bs)
    have v := ho (false::bs)
    simp only [List.map_cons,Bool.not_true,Bool.not_false] at u v
    unfold av; grind

theorem evenContraction {gs : Panel} {a q : Rat} (hc : good a q gs)
    (ha : valid a) (hl : 0 ≤ q) (hu : q ≤ 1) (f : F)
    (hz : cube gs.length f = 0) (he : evenF f) :
    energy a gs f ≤ q*q*norm gs.length f := by
  induction gs generalizing f with
  | nil =>
    change f [] = 0 at hz
    change f []*f [] ≤ q*q*(f []*f [])
    rw [hz]; grind
  | cons ps gs ih =>
    have ht := (List.forall_mem_cons.mp hc).2
    have sym : evenF (av f) ∧ oddF (diff f) := by
      constructor <;> intro bs <;>
        have u := he (true::bs) <;>
        have v := he (false::bs) <;>
        simp only [List.map_cons,Bool.not_true,Bool.not_false] at u v
      · unfold av; grind
      · unfold diff; grind
    have h := step hc ha hu f
    have e := ih ht (av f) hz sym.1
    have d := Rat.mul_le_mul_of_nonneg_left
      (centered ht ha hl hu (diff f) (oddZero _ _ sym.2)) hl
    rw [List.length_cons,normSucc]; grind

theorem cubeBound (n : Nat) (g : F) (le : ∀ bs, g bs ≤ 1) : cube n g ≤ 1 := by
  induction n generalizing g with
  | zero => exact le []
  | succ n ih =>
    rw [cube]; apply ih; intro bs
    have u := le (true::bs)
    have v := le (false::bs)
    unfold av; grind

theorem symmetricSelection {gs : Panel} {a q : Rat} (hc : good a q gs)
    (ha : valid a) (hl : 0 ≤ q) (hu : q ≤ 1) (f : F)
    (hz : cube gs.length f = 0) (he : evenF f) (hb : ∀ bs, -1 ≤ f bs ∧ f bs ≤ 1) :
    energy a gs f ≤ q*q := by
  have n : norm gs.length f ≤ 1 := by
    apply cubeBound; intro bs
    have h := hb bs
    have := Rat.mul_nonneg (show 0 ≤ 1-f bs by grind) (show 0 ≤ 1+f bs by grind)
    grind
  have := evenContraction hc ha hl hu f hz he
  have := Rat.mul_le_mul_of_nonneg_left n (sq q)
  grind

-- Direct integration over the product posterior on the hidden signs.
def posterior : List Rat → F → Rat
  | [],f => f []
  | r::rs,f => prob r true * posterior rs (fun bs => f (true::bs)) +
                 prob r false * posterior rs (fun bs => f (false::bs))

theorem posteriorLinear (rs : List Rat) (f g : F) (s t : Rat) :
    posterior rs (fun bs => s*f bs+t*g bs) = s*posterior rs f+t*posterior rs g := by
  induction rs generalizing f g with
  | nil => rfl
  | cons r rs ih =>
    rw [posterior,posterior,posterior,
        ih (fun bs => f (true::bs)) (fun bs => g (true::bs)),
        ih (fun bs => f (false::bs)) (fun bs => g (false::bs))]
    grind

theorem opLaw (rs : List Rat) (f : F) : op rs f = posterior rs f := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih =>
    let u : F := fun bs => f (true::bs)
    let v : F := fun bs => f (false::bs)
    have h : av f = fun bs => 1/2*u bs+1/2*v bs := by funext bs; unfold av u v; grind
    have k : diff f = fun bs => 1/2*u bs+(-1/2)*v bs := by funext bs; unfold diff u v; grind
    rw [op,ih,ih,h,k,posteriorLinear,posteriorLinear,posterior]
    simp [prob,u,v]
    grind

#print axioms admissible
#print axioms opLaw
#print axioms factorLaw
#print axioms two
#print axioms integrate
#print axioms smallMoment
#print axioms rowBound
#print axioms centered
#print axioms evenContraction
#print axioms symmetricSelection
end Symmetry
