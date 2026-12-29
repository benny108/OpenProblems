import Init

/- Section 3.3. Algebra of a bounded probability update.
   Scores and inputs are rational. The arguments start after constructing
   the independent bounded scores with the stated mean constraints. -/
namespace Update

def A (p : Rat) := p*(1-p)
def step (p a : Rat) := p+a*A p

theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have n : 0 ≤ -x := by grind
  have := Rat.mul_nonneg n n
  grind

theorem bounds (p : Rat) (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ A p ∧ A p ≤ 1/4 := by
  have := sq (2*p-1)
  have := Rat.mul_nonneg hp (show 0 ≤ 1-p by grind)
  unfold A
  grind

theorem mono (p q a : Rat) (hp : 0 ≤ p) (h : p ≤ q) (hq : q ≤ 1)
    (l : -1/2 ≤ a) (r : a ≤ 1/2) :
    (q-p)/2 ≤ step q a-step p a := by
  have u := Rat.mul_nonneg (show 0 ≤ a+1/2 by grind) (show 0 ≤ 2-p-q by grind)
  have v := Rat.mul_nonneg (show 0 ≤ 1/2-a by grind) (show 0 ≤ p+q by grind)
  have := Rat.mul_nonneg (show 0 ≤ q-p by grind) (show 0 ≤ 1/2+a*(1-p-q) by grind)
  unfold step A
  grind

theorem valid (p a : Rat) (hp : 0 < p) (hq : p < 1)
    (l : -1/2 ≤ a) (r : a ≤ 1/2) :
    0 < step p a ∧ step p a < 1 := by
  have := mono 0 p a (by grind) (by grind) (by grind) l r
  have := mono p 1 a (by grind) (by grind) (by grind) l r
  unfold step A at *
  grind

theorem inverse (p y d a : Rat) (e : d*d=(1+a)*(1+a)-4*a*y)
    (b : p*(1+a+d)=2*y) (hd : 0 < 1+a+d) : step p a = y := by
  have h := congrArg (fun z => p*p*z) e
  have k := congrArg (fun z => z*(1+a+d)) b
  have m := congrArg (fun z => z*(2*a*p)) b
  have l : (step p a-y)*(1+a+d) = 0 := by unfold step A; grind
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_left _ hd
    grind
  · apply Rat.le_of_mul_le_mul_left _ hd
    grind

theorem potential (p t y : Rat) (hp : 0 ≤ p) (hq : p ≤ 1)
    (l : -1 ≤ y) (r : y ≤ 1) :
    (1-t*t/4)*A p+p+2*(1-p)*(step p (t*y)-p) ≤ A (step p (t*y))+step p (t*y) := by
  have b := bounds p hp hq
  have h := Rat.mul_nonneg (show 0 ≤ 1+y by grind) (show 0 ≤ 1-y by grind)
  have j := Rat.mul_nonneg (sq (t*A p)) h
  have k := Rat.mul_nonneg (Rat.mul_nonneg (sq t) b.1) (show 0 ≤ 1/4-A p by grind)
  unfold step A at *
  grind

theorem chord (u y : Rat) (l : -1 ≤ y) (r : y ≤ 1) :
    1-u*u ≤ (1-u*y)*(1+u*y) := by
  have h := Rat.mul_nonneg (show 0 ≤ 1+y by grind) (show 0 ≤ 1-y by grind)
  have := Rat.mul_nonneg (sq u) h
  grind

theorem contract (p m u : Rat) (hp : 0 ≤ p) (hq : p ≤ 1) (e : u=(1-p)*m/2) :
    1-u*m ≤ (1-u*u)*(1-(1-p)*m*m/4) := by
  have a := Rat.mul_nonneg (sq m) (bounds p hp hq).1
  have b := Rat.mul_nonneg (sq (u*m)) (show 0 ≤ 1-p by grind)
  unfold A at a
  rw [e] at *
  grind

def odds (p : Rat) := (1-p)/p

theorem affineOdds (p m y u : Rat) (hp : 0 < p) (hq : p < 1)
    (hl : -1 ≤ y) (hr : y ≤ 1) (hm : 0 ≤ m) (hu : m ≤ 1)
    (e : u=(1-p)*m/2) :
    (1-u*u)*odds (step p (m/2*y)) ≤
    (1-u*u)*(1-m*m/4)*odds p + u*(m-y)/p := by
  have nl := Rat.mul_nonneg hm (show 0 ≤ 1+y by grind)
  have nr := Rat.mul_nonneg hm (show 0 ≤ 1-y by grind)
  have hb := (valid p (m/2*y) hp hq (by grind) (by grind)).1
  have c := chord u y hl hr
  have d := contract p m u (by grind) (by grind) e
  have i : step p (m/2*y) = p*(1+u*y) := by rw [e]; unfold step A; grind
  have j := Rat.mul_le_mul_of_nonneg_left c (show 0 ≤ p by grind)
  have k := congrArg (fun z => z*(1-u*y)) i
  have l : (1-u*u)*p ≤ (1-u*y)*step p (m/2*y) := by grind
  have l' : (1-u*u)*(p/step p (m/2*y)) ≤ 1-u*y := by
    apply Rat.le_of_mul_le_mul_left _ hb
    have o : step p (m/2*y)*(p/step p (m/2*y))=p := by grind
    have := congrArg (fun z => z*(1-u*u)) o
    grind
  have o : p*odds p=1-p := by unfold odds; grind
  have o' : p*odds (step p (m/2*y))=p/step p (m/2*y)-p := by
    unfold odds
    grind
  have g := congrArg (fun z => z*((1-u*u)*(1-m*m/4))) o
  have g' := congrArg (fun z => z*(1-u*u)) o'
  have f : p*(u*(m-y)/p)=u*(m-y) := by grind
  apply Rat.le_of_mul_le_mul_left _ hp
  grind

structure Atom where
  y : Rat
  lo : -1 ≤ y
  hi : y ≤ 1
  mass : Rat
  pos : 0 ≤ mass

def avg (f : Rat → Rat) : List Atom → Rat
  | [] => 0
  | i::is => i.mass*f i.y + avg f is

structure Block where
  atoms : List Atom
  m : Rat
  lo : 0 ≤ m
  hi : m ≤ 1
  unit : avg (fun _ => 1) atoms = 1
  signal : m ≤ avg (fun y => y) atoms

theorem averageAffine (f : Rat → Rat) (a b c : Rat) (xs : List Atom)
    (h : ∀ i : Atom, a*f i.y ≤ b+c*i.y) :
    a*avg f xs ≤ b*avg (fun _ => 1) xs + c*avg (fun y => y) xs := by
  induction xs with
  | nil => simp only [avg]; grind
  | cons i is ih =>
    have := Rat.mul_le_mul_of_nonneg_left (h i) i.pos
    simp only [avg]
    grind

theorem strongStep (p : Rat) (B : Block) (hp : 0 < p) (hq : p < 1) :
    avg (fun y => odds (step p (B.m/2*y))) B.atoms ≤
    (1-B.m*B.m/4)*odds p := by
  let u := (1-p)*B.m/2
  have m0 := B.lo
  have m1 := B.hi
  have u0 : 0 ≤ u := by
    have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) m0
    unfold u; grind
  have u1 : u ≤ 1/2 := by
    have := Rat.mul_nonneg (show 0 ≤ p by grind) m0
    unfold u; grind
  have h := Rat.mul_nonneg u0 (show 0 ≤ 1/2-u by grind)
  have v : 0 < 1-u*u := by grind
  have q : 0 ≤ u/p := by apply Rat.le_of_mul_le_mul_left _ hp; grind
  have r := Rat.mul_le_mul_of_nonneg_left B.signal q
  let f := fun y => odds (step p (B.m/2*y))
  let b := (1-u*u)*(1-B.m*B.m/4)*odds p+(u/p)*B.m
  have z : ∀ i : Atom, (1-u*u)*f i.y ≤ b+(-(u/p))*i.y := by
    intro i
    have := affineOdds p B.m i.y u hp hq i.lo i.hi m0 m1 rfl
    unfold b f
    grind
  have k := averageAffine f _ b _ B.atoms z
  rw [B.unit] at k
  apply Rat.le_of_mul_le_mul_left _ v
  unfold b f at k
  grind

def terminalOdds (p : Rat) : List Block → Rat
  | [] => odds p
  | b::bs => avg (fun y => terminalOdds (step p (b.m/2*y)) bs) b.atoms

def factor : List Block → Rat
  | [] => 1
  | b::bs => (1-b.m*b.m/4)*factor bs

theorem factorPos (bs : List Block) : 0 ≤ factor bs := by
  induction bs with
  | nil => simp only [factor]; grind
  | cons b bs ih =>
    have := Rat.mul_nonneg b.lo (show 0 ≤ 1-b.m by have := b.hi; grind)
    have := b.hi
    rw [factor]
    exact Rat.mul_nonneg (by grind) ih

theorem avgMono (f g : Rat → Rat) (c : Rat) (xs : List Atom)
    (h : ∀ i : Atom, f i.y ≤ c*g i.y) : avg f xs ≤ c*avg g xs := by
  induction xs with
  | nil => simp only [avg]; grind
  | cons i is ih =>
    have := Rat.mul_le_mul_of_nonneg_left (h i) i.pos
    simp only [avg]
    grind

theorem strong (p : Rat) (bs : List Block) (hp : 0 < p) (hq : p < 1) :
    terminalOdds p bs ≤ factor bs * odds p := by
  induction bs generalizing p with
  | nil => simp only [terminalOdds,factor]; grind
  | cons b bs ih =>
    have m0 := b.lo
    have m1 := b.hi
    have h : ∀ i : Atom, terminalOdds (step p (b.m/2*i.y)) bs ≤
        factor bs * odds (step p (b.m/2*i.y)) := by
      intro i
      have l := Rat.mul_nonneg m0 (show 0 ≤ 1+i.y by have := i.lo; grind)
      have r := Rat.mul_nonneg m0 (show 0 ≤ 1-i.y by have := i.hi; grind)
      have z := valid p (b.m/2*i.y) hp hq (by grind) (by grind)
      exact ih _ z.1 z.2
    have k := avgMono (fun y => terminalOdds (step p (b.m/2*y)) bs)
      (fun y => odds (step p (b.m/2*y))) (factor bs) b.atoms h
    have := Rat.mul_le_mul_of_nonneg_left (strongStep p b hp hq) (factorPos bs)
    rw [terminalOdds,factor]
    grind

/- A finite law of scores in [-1,1], with a fixed stake. -/
structure Round where
  atoms : List Atom
  t : Rat
  lo : 0 ≤ t
  hi : t ≤ 1/2
  unit : avg (fun _ => 1) atoms = 1

def mean (b : Round) := avg (fun y => y) b.atoms

def terminal (p : Rat) : List Round → Rat
  | [] => p
  | b::bs => avg (fun y => terminal (step p (b.t*y)) bs) b.atoms

theorem move (p : Rat) (hp : 0 < p) (hq : p < 1) (b : Round) (i : Atom) :
    0 < step p (b.t*i.y) ∧ step p (b.t*i.y) < 1 := by
  have l := Rat.mul_nonneg b.lo (show 0 ≤ 1+i.y by have := i.lo; grind)
  have r := Rat.mul_nonneg b.lo (show 0 ≤ 1-i.y by have := i.hi; grind)
  have := b.hi
  exact valid p (b.t*i.y) hp hq (by grind) (by grind)

theorem size (p : Rat) (bs : List Round) (hp : 0 < p) (hq : p < 1)
    (h : ∀ b ∈ bs, mean b ≤ 0) : terminal p bs ≤ p := by
  induction bs generalizing p with
  | nil => simp only [terminal]; grind
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at h
    have k := averageAffine (fun y => terminal (step p (b.t*y)) bs)
      1 p (b.t*A p) b.atoms (by
        intro i
        have v := move p hp hq b i
        have := ih _ v.1 v.2 h.2
        unfold step at *
        grind)
    rw [b.unit] at k
    have u := Rat.mul_le_mul_of_nonneg_left h.1 (Rat.mul_nonneg b.lo
      (bounds p (by grind) (by grind)).1)
    unfold mean at u
    rw [terminal]
    grind

def budget : List Round → Rat
  | [] => 0
  | b::bs => b.t*b.t+budget bs

theorem budgetPos (bs : List Round) : 0 ≤ budget bs := by
  induction bs with
  | nil => simp only [budget]; grind
  | cons b bs ih => rw [budget]; have := sq b.t; grind

theorem weakStep (p t y c : Rat) (hp : 0 ≤ p) (hq : p ≤ 1)
    (l : -1 ≤ y) (r : y ≤ 1) (hc : 0 ≤ c) :
    p+c*(1-t*t/4)*A p + (1+c*(1-2*p))*t*A p*y ≤
    step p (t*y)+c*A (step p (t*y)) := by
  have := Rat.mul_le_mul_of_nonneg_left (potential p t y hp hq l r) hc
  unfold step at *
  grind

theorem slope (p x s c : Rat) (_hp : 0 ≤ p) (hq : p ≤ 1)
    (hx : 0 ≤ x) (hy : x ≤ 1) (hs : 0 ≤ s) (ht : s ≤ 1/4)
    (e : c=5/4*x*s) :
    0 ≤ 1+c*(1-2*p) ∧ 5/4*x+c/4 ≤ (1+c*(1-2*p))*2*x := by
  have a := Rat.mul_le_mul_of_nonneg_left ht hx
  have b := Rat.mul_nonneg hx hs
  have g : 0 ≤ c := by grind
  have v := Rat.mul_le_mul_of_nonneg_left hq g
  have u := Rat.mul_le_mul_of_nonneg_left (show 11/16 ≤ 1+c*(1-2*p) by grind) hx
  grind

theorem weakAux (p x : Rat) (bs : List Round) (hp : 0 < p) (hq : p < 1)
    (hx : 0 ≤ x) (hy : x ≤ 1) (ht : budget bs ≤ 1/4)
    (h : ∀ b ∈ bs, 2*x*b.t ≤ mean b) :
    p+5/4*x*budget bs*A p ≤ terminal p bs := by
  induction bs generalizing p with
  | nil => simp only [budget,terminal]; grind
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at h
    rw [budget] at ht
    have z := sq b.t
    have hb : budget bs ≤ 1/4 := by grind
    let c := 5/4*x*budget bs
    have hc : 0 ≤ c := by
      have := Rat.mul_nonneg hx (budgetPos bs)
      unfold c; grind
    let m := (1+c*(1-2*p))*b.t*A p
    let w := p+c*(1-b.t*b.t/4)*A p
    have k := averageAffine (fun y => terminal (step p (b.t*y)) bs)
      (-1) (-w) (-m) b.atoms (by
        intro i
        have v := move p hp hq b i
        have u := ih _ v.1 v.2 hb h.2
        have l := weakStep p b.t i.y c (by grind) (by grind) i.lo i.hi hc
        unfold w m c at *
        grind)
    rw [b.unit] at k
    have f := slope p x (budget bs) c (by grind) (by grind) hx hy (budgetPos bs) hb rfl
    have a := (bounds p (by grind) (by grind)).1
    have g := Rat.mul_le_mul_of_nonneg_left h.1 (Rat.mul_nonneg (Rat.mul_nonneg f.1 b.lo) a)
    have j := Rat.mul_le_mul_of_nonneg_left f.2 (Rat.mul_nonneg z a)
    unfold mean at g
    rw [budget, terminal]
    unfold w m c at *
    grind

theorem weak (p x : Rat) (bs : List Round) (hp : 0 < p) (hq : p < 1)
    (hx : 0 ≤ x) (hy : x ≤ 1) (ht : budget bs = 1/4)
    (h : ∀ b ∈ bs, 2*x*b.t ≤ mean b) :
    p+5/16*x*A p ≤ terminal p bs := by
  have k := weakAux p x bs hp hq hx hy (by grind) h
  rw [ht] at k
  grind

#print axioms size
#print axioms mono
#print axioms valid
#print axioms inverse
#print axioms potential
#print axioms weak
#print axioms strong
end Update
