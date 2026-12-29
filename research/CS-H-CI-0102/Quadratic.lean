import Init

/-! Quadratic test in the independent sign model. Each block is a list.
    A block recursion tracks the linear and quadratic sums together.
    The rational laws include either endpoint of the binary simplex. -/
namespace Quadratic

structure Item where
  d : Rat
  t : Rat
  e : Rat
  lo : 0 ≤ d
  hi : d ≤ 1
  left : -1 ≤ t
  right : t ≤ 1

abbrev Block := List Item
abbrev Panel := List Block
def mass (x : Item) := x.d*x.d
def drift (x : Item) := x.d*x.t
def allowance (x : Item) := x.d*x.e
def noise (x : Item) := mass x - drift x*drift x
def total {α} (f : α → Rat) : List α → Rat
  | [] => 0
  | x::xs => f x + total f xs

def edges (f : Item → Rat) : Block → Rat
  | [] => 0
  | x::xs => f x*total f xs + edges f xs

def I := total (edges mass)
def B := total (edges allowance)
def mu := total (edges drift)
def S := total mass
def valid (v : Item → Rat) (g : Block) :=
  ∀ x ∈ g, -v x ≤ drift x ∧ drift x ≤ v x

theorem square (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have n : 0 ≤ -x := by grind
  have := Rat.mul_nonneg n n
  grind

theorem base (x : Item) :
    0 ≤ mass x ∧ mass x ≤ 1 ∧ 0 ≤ noise x ∧ noise x ≤ mass x := by
  have a := x.lo
  have b := x.hi
  have l := x.left
  have h := x.right
  have u := Rat.mul_nonneg (show 0 ≤ 1-x.d by grind) (show 0 ≤ 1+x.d by grind)
  have v := Rat.mul_nonneg (show 0 ≤ 1-x.t by grind) (show 0 ≤ 1+x.t by grind)
  have := Rat.mul_nonneg (square x.d) v
  have k := square (x.d*x.t)
  have m := square x.d
  unfold noise mass drift
  grind

def toss (x : Item) (p q : Rat) := ((1+x.t)*p+(1-x.t)*q)/2

theorem tossMono (x : Item) {p q p' q' : Rat} (hp : p ≤ p') (hq : q ≤ q') :
    toss x p q ≤ toss x p' q' := by
  have l := x.left
  have h := x.right
  have a := Rat.mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+x.t by grind)
  have b := Rat.mul_le_mul_of_nonneg_left hq (show 0 ≤ 1-x.t by grind)
  unfold toss
  grind

/- On inserting the current weighted sign y, (s,t) becomes (s+y,t+ys).
   Thus each unordered pair is counted exactly once. -/
def walk : Block → (Rat → Rat → Rat) → Rat
  | [], f => f 0 0
  | x::xs,f => toss x
      (walk xs (fun s t => f (s+x.d) (t+x.d*s)))
      (walk xs (fun s t => f (s-x.d) (t-x.d*s)))

def law : Panel → (Rat → Rat) → Rat
  | [], f => f 0
  | g::gs,f => walk g (fun _ t => law gs (fun u => f (t+u)))

theorem walkMono (g : Block) (f h : Rat → Rat → Rat) (le : ∀ s t, f s t ≤ h s t) :
    walk g f ≤ walk g h := by
  induction g generalizing f h with
  | nil => exact le 0 0
  | cons x xs ih =>
    rw [walk,walk]
    apply tossMono <;> apply ih <;> intro s t <;> apply le

theorem lawMono (gs : Panel) (f h : Rat → Rat) (le : ∀ t, f t ≤ h t) :
    law gs f ≤ law gs h := by
  induction gs generalizing f h with
  | nil => exact le 0
  | cons g gs ih =>
    rw [law,law]
    apply walkMono
    intro s t
    exact ih _ _ (fun _ => le _)

def cross : Block → Rat
  | [] => 0
  | x::xs => cross xs + drift x*total noise xs + noise x*total drift xs

def variance : Block → Rat
  | [] => 0
  | x::xs => variance xs + mass x*total noise xs + 2*drift x*cross xs +
        noise x*total drift xs*total drift xs

def poly (s t a b k : Rat) := (t+a*s+b)^2 + k
def predicted (g : Block) (a b k : Rat) :=
  (edges drift g+a*total drift g+b)^2 + variance g +
    2*a*cross g + a^2*total noise g + k

theorem moment (g : Block) (a b k : Rat) :
    walk g (fun s t => poly s t a b k) = predicted g a b k := by
  induction g generalizing a b with
  | nil => simp only [walk,poly,predicted,edges,total,variance,cross]; grind
  | cons x xs ih =>
    have plus (s t : Rat) : poly (s+x.d) (t+x.d*s) a b k =
        poly s t (a+x.d) (b+a*x.d) k := by unfold poly; grind
    have minus (s t : Rat) : poly (s-x.d) (t-x.d*s) a b k =
        poly s t (a-x.d) (b-a*x.d) k := by unfold poly; grind
    rw [walk]
    simp only [plus,minus,ih]
    simp only [predicted,edges,total,variance,cross,toss,noise,mass,drift]
    grind

theorem panelMoment (gs : Panel) (b k : Rat) :
    law gs (fun t => (t+b)^2 + k) = (mu gs + b)^2 + total variance gs + k := by
  induction gs generalizing b k with
  | nil => simp only [law,mu,total]; grind
  | cons g gs ih =>
    have step (s t : Rat) : law gs (fun u => (t+u+b)^2+k) =
        poly s t 0 (mu gs + b) (total variance gs+k) := by
      have e (u : Rat) : (t+u+b)^2+k = (u+(t+b))^2+k := by grind
      simp only [e,ih,poly]
      grind
    rw [law]
    rw [funext (fun s => funext (step s)),moment]
    simp only [predicted,mu,total]
    grind

theorem linearId (g : Block) :
    total noise g + total drift g * total drift g = S g + 2*edges drift g := by
  unfold S
  induction g with
  | nil => simp only [total,edges]; grind
  | cons x xs ih =>
    simp only [total,edges,noise]
    grind

theorem sandwich {a b x y : Rat} (h : -a ≤ x ∧ x ≤ a) (k : -b ≤ y ∧ y ≤ b) :
    -(a*b) ≤ x*y ∧ x*y ≤ a*b := by
  have p := Rat.mul_nonneg (show 0 ≤ a+x by grind) (show 0 ≤ b+y by grind)
  have q := Rat.mul_nonneg (show 0 ≤ a-x by grind) (show 0 ≤ b-y by grind)
  have r := Rat.mul_nonneg (show 0 ≤ a+x by grind) (show 0 ≤ b-y by grind)
  have s := Rat.mul_nonneg (show 0 ≤ a-x by grind) (show 0 ≤ b+y by grind)
  grind

theorem bounded (v : Item → Rat) (g : Block) (h : valid v g) :
    (-total v g ≤ total drift g ∧ total drift g ≤ total v g) ∧
    (-edges v g ≤ edges drift g ∧ edges drift g ≤ edges v g) := by
  induction g with
  | nil => simp only [total,edges]; grind
  | cons x xs ih =>
    rw [valid,List.forall_mem_cons] at h
    have b := ih h.2
    have a := sandwich h.1 b.1
    simp only [total,edges]
    grind

theorem pos (g : Block) :
    0 ≤ S g ∧ 0 ≤ total noise g ∧ total noise g ≤ S g ∧ 0 ≤ edges mass g := by
  unfold S
  induction g with
  | nil => simp only [total,edges]; grind
  | cons x xs ih =>
    have h := base x
    have := Rat.mul_nonneg h.1 ih.1
    simp only [total,edges]
    grind

theorem crossBound (v : Item → Rat) (g : Block) (h : valid v g) :
    -(S g*total v g) ≤ cross g ∧ cross g ≤ S g*total v g := by
  induction g with
  | nil => simp only [S,total,cross]; grind
  | cons x xs ih =>
    rw [valid,List.forall_mem_cons] at h
    have c := ih h.2
    have l := (bounded v xs h.2).1
    have hx := base x
    have b := pos xs
    have t := sandwich h.1 (show -S xs ≤ total noise xs ∧ total noise xs ≤ S xs by grind)
    have u := sandwich (show -mass x ≤ noise x ∧ noise x ≤ mass x by grind) l
    have m := Rat.mul_nonneg hx.1 (show 0 ≤ v x by grind)
    rw [show S (x::xs) = mass x + S xs from rfl,total,cross]
    grind

theorem varBound (v : Item → Rat) (g : Block) (h : valid v g) :
    variance g ≤ edges mass g + 2*S g*edges v g := by
  induction g with
  | nil => simp only [S,variance,total,edges]; grind
  | cons x xs ih =>
    rw [valid,List.forall_mem_cons] at h
    have c := ih h.2
    have k := sandwich h.1 (crossBound v xs h.2)
    have p := base x
    have q := bounded v xs h.2
    have a := Rat.mul_le_mul_of_nonneg_left q.2.2 p.1
    have b := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ v x by grind)
      (Rat.mul_nonneg p.1 (show 0 ≤ total v xs by grind))
    have r := Rat.mul_le_mul_of_nonneg_right p.2.2.2 (square (total drift xs))
    have e := congrArg (fun t => mass x*t) (linearId xs)
    rw [show S (x::xs) = mass x + S xs from rfl,variance,edges,edges]
    change _ ≤ mass x * S xs + _ + _
    grind

theorem boundMass (g : Block) : S g*S g ≤ S g + 2*edges mass g := by
  induction g with
  | nil => simp only [S,total,edges]; grind
  | cons x xs ih =>
    have h := base x
    have a := Rat.mul_le_mul_of_nonneg_left h.2.1 h.1
    rw [show S (x::xs) = mass x + S xs from rfl,edges]
    change _ ≤ _ + 2*(mass x*S xs+_)
    grind

theorem totalBound (gs : Panel) :
    0 ≤ I gs ∧ ∀ g ∈ gs, edges mass g ≤ I gs := by
  unfold I
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    have h := pos g
    rw [total,List.forall_mem_cons]
    grind

theorem massRatio (gs : Panel) (g : Block) (hg : g ∈ gs) (big : 2346 ≤ I gs) :
    S g ≤ I gs/34 := by
  have h := (totalBound gs).2 g hg
  have k := boundMass g
  by_cases s : S g ≤ I gs / 34
  · exact s
  have a := Rat.mul_pos (show 0 < S g-I gs/34 by grind) (show 0 < S g+I gs/34-1 by grind)
  have b := Rat.mul_nonneg (show 0 ≤ I gs - 2346 by grind) (show 0 ≤ I gs by grind)
  grind

def H0 (gs : Panel) := ∀ g ∈ gs, ∀ x ∈ g, -x.e ≤ x.t ∧ x.t ≤ x.e
def H1 (gs : Panel) := ∀ g ∈ gs,
  (∀ x ∈ g, x.d ≤ x.t) ∨ (∀ x ∈ g, x.t ≤ -x.d)

theorem nullBlock (g : Block) (h : ∀ x ∈ g, -x.e ≤ x.t ∧ x.t ≤ x.e) :
    edges drift g ≤ edges allowance g ∧ 0 ≤ edges allowance g ∧
    variance g ≤ edges mass g + 2*S g*edges allowance g := by
  have k : valid allowance g := by
    intro x hx
    have l := Rat.mul_le_mul_of_nonneg_left (h x hx).1 x.lo
    have r := Rat.mul_le_mul_of_nonneg_left (h x hx).2 x.lo
    unfold allowance drift
    grind
  have a := bounded allowance g k
  have v := varBound allowance g k
  grind

theorem edgeMono (v : Item → Rat) (g : Block) (h : ∀ x ∈ g, mass x ≤ v x) :
    S g ≤ total v g ∧ edges mass g ≤ edges v g := by
  induction g with
  | nil => simp only [S,total,edges]; grind
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    have k := ih h.2
    have a := base x
    have p := pos xs
    have l := Rat.mul_le_mul_of_nonneg_left k.1 a.1
    have r := Rat.mul_le_mul_of_nonneg_right h.1 (show 0 ≤ total v xs by grind)
    rw [show S (x::xs) = mass x + S xs from rfl,total,edges,edges]
    change _ ∧ mass x * S xs + _ ≤ _
    grind

theorem negEdges (g : Block) :
    total (fun x => -drift x) g = -total drift g ∧
    edges (fun x => -drift x) g = edges drift g := by
  induction g <;> simp only [total,edges] <;> grind

theorem altBlock (g : Block) (h : (∀ x ∈ g, x.d ≤ x.t) ∨ (∀ x ∈ g, x.t ≤ -x.d)) :
    edges mass g ≤ edges drift g ∧ 0 ≤ edges drift g ∧
    variance g ≤ edges mass g + 2*S g*edges drift g := by
  have aux (v : Item → Rat) (e : edges v g = edges drift g)
      (k : ∀ x ∈ g, mass x ≤ v x ∧ (v x = drift x ∨ v x = -drift x)) :
      edges mass g ≤ edges drift g ∧ 0 ≤ edges drift g ∧
      variance g ≤ edges mass g + 2*S g*edges drift g := by
    have hv : valid v g := by
      intro x hx
      have := k x hx
      have m := base x
      grind
    have p := pos g
    have z := edgeMono v g (fun x hx => (k x hx).1)
    have b := varBound v g hv
    rw [e] at b
    grind
  cases h with
  | inl hp =>
    apply aux drift rfl
    intro x hx
    exact ⟨Rat.mul_le_mul_of_nonneg_left (hp x hx) x.lo, Or.inl rfl⟩
  | inr hn =>
    apply aux (fun x => -drift x) (negEdges g).2
    intro x hx
    have := Rat.mul_le_mul_of_nonneg_left (hn x hx) x.lo
    unfold mass drift
    grind

theorem aggregate (f : Block → Rat) (m : Rat) (gs : Panel)
    (hs : ∀ g ∈ gs, S g ≤ m)
    (hb : ∀ g ∈ gs, 0 ≤ f g ∧ variance g ≤ edges mass g + 2*S g*f g) :
    total variance gs ≤ I gs + 2*m*total f gs := by
  unfold I
  induction gs with
  | nil => simp only [total]; grind
  | cons g gs ih =>
    rw [List.forall_mem_cons] at hs hb
    have := ih hs.2 hb.2
    have t := Rat.mul_le_mul_of_nonneg_right hs.1 hb.1.1
    simp only [total]
    grind

theorem sumLE (f h : Block → Rat) (gs : Panel) (k : ∀ g ∈ gs, f g ≤ h g) :
    total f gs ≤ total h gs := by
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    rw [List.forall_mem_cons] at k
    have := ih k.2
    simp only [total]
    grind

theorem walkScale (g : Block) (c : Rat) (f : Rat → Rat → Rat) :
    walk g (fun s t => c*f s t) = c*walk g f := by
  induction g generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [walk,ih,toss]; grind

theorem lawScale (gs : Panel) (c : Rat) (f : Rat → Rat) :
    law gs (fun t => c*f t) = c*law gs f := by
  induction gs generalizing f with
  | nil => rfl
  | cons g gs ih => simp only [law,ih,walkScale]

def hit (q t : Rat) : Rat := if q ≤ 2*t then 1 else 0
def miss (q t : Rat) : Rat := if 2*t < q then 1 else 0

theorem cantelli (gs : Panel) (f : Rat → Rat) (a b r u : Rat) (ha : 0 < a)
    (hr : 0 ≤ r) (he : (mu gs+b)^2 = (r*a)^2) (hu : (1+r)*u = r)
    (hv : total variance gs ≤ r*a^2)
    (hle : ∀ t, (a+r*a)^2*f t ≤ (t+b)^2+0) : law gs f ≤ u := by
  have z := lawMono gs _ _ hle
  rw [lawScale,panelMoment] at z
  have p := Rat.mul_nonneg hr (show 0 ≤ a by grind)
  have d : 0 < a+r*a := by grind
  have e := congrArg (fun w => (a+r*a)*a*w) hu
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos d d)
  rw [he] at z
  have eq : (a+r*a)*(a+r*a)*u = (r*a)^2 + r*a^2 := by
    calc
      _ = (a+r*a)*a*((1+r)*u) := by grind
      _ = (a+r*a)*a*r := e
      _ = _ := by grind
  rw [eq]
  grind

theorem tailSquare (x y : Rat) (hy : 0 ≤ y) (hx : y ≤ x ∨ x ≤ -y) :
    y^2 ≤ x^2 := by
  cases hx with
  | inl h =>
    have := Rat.mul_nonneg (show 0 ≤ x-y by grind) (show 0 ≤ x+y by grind)
    grind
  | inr h =>
    have := Rat.mul_nonneg (show 0 ≤ -x-y by grind) (show 0 ≤ -x+y by grind)
    grind

theorem upper (gs : Panel) (a r u : Rat) (ha : 0 < a) (hr : 0 ≤ r)
    (hu : (1+r)*u = r) (gap : mu gs+a ≤ I gs/2)
    (hv : total variance gs ≤ r*a^2) : law gs (hit (I gs)) ≤ u := by
  apply cantelli gs _ a (r*a - mu gs) r u ha hr (by grind) hu hv
  intro t
  have p := Rat.mul_nonneg hr (show 0 ≤ a by grind)
  unfold hit
  split
  · have := tailSquare (t+(r*a-mu gs)) (a+r*a) (by grind) (Or.inl (by grind))
    grind
  · have := square (t+(r*a-mu gs))
    grind

theorem lower (gs : Panel) (a r u : Rat) (ha : 0 < a) (hr : 0 ≤ r)
    (hu : (1+r)*u = r) (gap : I gs/2+a ≤ mu gs)
    (hv : total variance gs ≤ r*a^2) : law gs (miss (I gs)) ≤ u := by
  apply cantelli gs _ a (-(r*a) - mu gs) r u ha hr (by grind) hu hv
  intro t
  have p := Rat.mul_nonneg hr (show 0 ≤ a by grind)
  unfold miss
  split
  · have := tailSquare (t+(-(r*a)-mu gs)) (a+r*a) (by grind) (Or.inr (by grind))
    grind
  · have := square (t+(-(r*a)-mu gs))
    grind

theorem size (gs : Panel) (big : 2346 ≤ I gs) (budget : B gs ≤ I gs/8)
    (h : H0 gs) : law gs (hit (I gs)) ≤ 584/11141 := by
  have hb (g : Block) (hg : g ∈ gs) := nullBlock g (h g hg)
  have mean : mu gs ≤ B gs := sumLE _ _ gs (fun g hg => (hb g hg).1)
  have v : total variance gs ≤ I gs + 2*(I gs/34)*B gs :=
    aggregate (edges allowance) _ gs (fun g hg => massRatio gs g hg big)
      (fun g hg => (hb g hg).2)
  have p : 0 ≤ I gs := by grind
  have a := Rat.mul_nonneg (show 0 ≤ I gs - 2346 by grind) p
  have b := Rat.mul_le_mul_of_nonneg_left budget p
  apply upper gs (3*I gs/8) (584/10557) _ (by grind) (by grind) (by grind) (by grind)
  grind

theorem typeII (gs : Panel) (big : 2346 ≤ I gs)
    (h : H1 gs) : law gs (miss (I gs)) ≤ 278/1451 := by
  have hb (g : Block) (hg : g ∈ gs) := altBlock g (h g hg)
  have mean : I gs ≤ mu gs := sumLE _ _ gs (fun g hg => (hb g hg).1)
  have v : total variance gs ≤ I gs + 2*(I gs/34)*mu gs :=
    aggregate (edges drift) _ gs (fun g hg => massRatio gs g hg big)
      (fun g hg => (hb g hg).2)
  have p : 0 ≤ mu gs := by grind
  have a := Rat.mul_nonneg (show 0 ≤ mu gs - 2346 by grind) p
  have b := Rat.mul_le_mul_of_nonneg_left mean p
  apply lower gs (mu gs/2) (278/1173) _ (by grind) (by grind) (by grind) (by grind)
  grind

theorem risk (g₀ g₁ : Panel) (big₀ : 2346 ≤ I g₀) (big₁ : 2346 ≤ I g₁)
    (budget : B g₀ ≤ I g₀/8) (h₀ : H0 g₀) (h₁ : H1 g₁) :
    law g₀ (hit (I g₀)) + law g₁ (miss (I g₁)) < 1/4 := by
  have a := size g₀ big₀ budget h₀
  have b := typeII g₁ big₁ h₁
  grind

theorem original (g₀ g₁ : Panel) (big₀ : 4096 ≤ I g₀) (big₁ : 4096 ≤ I g₁)
    (budget : B g₀ ≤ I g₀/8) (h₀ : H0 g₀) (h₁ : H1 g₁) :
    law g₀ (hit (I g₀)) + law g₁ (miss (I g₁)) < 1/4 :=
  risk g₀ g₁ (by grind) (by grind) budget h₀ h₁

#print axioms risk
#print axioms original
end Quadratic
