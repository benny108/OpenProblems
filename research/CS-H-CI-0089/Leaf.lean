import Init

/-!
CS-H-CI-0089, C11. Joint rates for paired text interventions with two validation designs.
Bin Huang (@benny108), assisted by OpenAI Codex. Source and conventions in README.md.
-/
namespace Boundless.Curated.CS_H_CI_0089

def unitRange (x : Rat) : Prop := 0 ≤ x ∧ x ≤ 1
def dist (x y : Rat) : Rat := if x ≤ y then y-x else x-y
def total {n : Nat} (f : Fin n → Rat) := ((List.finRange n).map f).sum

/-- Two text interventions per context. g estimates the manipulated feature,
h estimates the common background. The annotator scores both rendered arms. -/
structure Panel (n : Nat) where
  text : Fin n → Bool → String
  g : String → Rat
  h : String → Rat
  label : Fin n → Bool → Rat

structure World (n : Nat) extends Panel n where
  feature : String → Rat
  background : String → Rat
  response : Fin n → Rat → Rat → Rat

variable {n : Nat}
def gold (w : World n) (i : Fin n) (t : Bool) :=
  w.response i (w.feature (w.text i t)) (w.background (w.text i false))

def rendered (w : World n) (i : Fin n) (t : Bool) :=
  w.response i (w.g (w.text i t)) (w.h (w.text i false))

def effect (w : World n) :=
  total (fun i => gold w i true - gold w i false) / (n : Rat)

/-- Budgets are total absolute errors per arm. No independence of the
representation and annotation errors is imposed. -/
def admissible (w : World n) (G H A : Nat) : Prop :=
  (∀ i x y, unitRange x → unitRange y → unitRange (w.response i x y)) ∧
  (∀ i x y u v, unitRange x → unitRange y → unitRange u → unitRange v →
    dist (w.response i x y) (w.response i u v) ≤ dist x u + dist y v) ∧
  (∀ i, w.text i false ≠ w.text i true ∧
    w.background (w.text i false) = w.background (w.text i true) ∧
    w.h (w.text i false) = w.h (w.text i true)) ∧
  (∀ i t, unitRange (w.feature (w.text i t)) ∧ unitRange (w.g (w.text i t)) ∧
    unitRange (w.background (w.text i t)) ∧ unitRange (w.h (w.text i t)) ∧
    unitRange (w.label i t)) ∧
  (∀ t, total (fun i => dist (w.feature (w.text i t)) (w.g (w.text i t))) ≤ (G : Rat)) ∧
  total (fun i => dist (w.background (w.text i false)) (w.h (w.text i false))) ≤ (H : Rat) ∧
  (∀ t, total (fun i => dist (rendered w i t) (w.label i t)) ≤ (A : Rat))

inductive Design where
  | annotation
  | joint

structure Reply where
  checked : Bool → Rat
  validation : Option ((Bool → Rat) × Rat × (Bool → Rat))

def answer (w : World n) (d : Design) (i : Fin n) : Reply :=
  ⟨rendered w i, match d with
    | .annotation => none
    | .joint => some (fun t => w.feature (w.text i t), w.background (w.text i false), gold w i)⟩

/-- A policy may stop early or choose another context after seeing the reply. -/
inductive Plan (n : Nat) : Nat → Type where
  | stop {m : Nat} : Rat → Plan n m
  | ask {m : Nat} : Fin n → (Reply → Plan n m) → Plan n (m+1)

def run (w : World n) (d : Design) : {m : Nat} → Plan n m → Rat
  | _, .stop y => y
  | _, .ask i next => run w d (next (answer w d i))

/-- A uniform finite seed with arbitrary positive support, independent of the world. -/
structure Estimator (n m : Nat) where
  seeds : Nat
  positive : 0 < seeds
  choose : Panel n → Fin seeds → Plan n m

def risk {m : Nat} (d : Design) (e : Estimator n m) (w : World n) :=
  total (fun j => (run w d (e.choose w.toPanel j) - effect w)^2) / (e.seeds : Rat)

def auditRate (n m b : Nat) : Rat :=
  ((b : Rat)/n)^2 * (1 - (m : Rat)/n) / (1 + (m : Rat)*b/n)

def matchesRate (n m G H A : Nat) (d : Design) (r c C : Rat) : Prop :=
  (∃ e : Estimator n m, ∀ w : World n, admissible w G H A → risk d e w ≤ C*r) ∧
  (∀ e : Estimator n m, ∃ w : World n, admissible w G H A ∧ c*r ≤ risk d e w)

/-- Uniform constants for both validation designs, including zero error,
no validation and complete validation. -/
def OpenProblem : Prop :=
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
  ∀ n m G H A : Nat, 2 ≤ n → m ≤ n → G+H+A ≤ n →
    matchesRate n m G H A .joint (auditRate n m (G+H+A)) c C ∧
    matchesRate n m G H A .annotation
      ((((G : Rat)+H)/n)^2 + auditRate n m A) c C

end Boundless.Curated.CS_H_CI_0089

-- Bin Huang (@benny108) with OpenAI Codex. Reduction to hidden bit means.
namespace Boundless.Curated.CS_H_CI_0089.Hidden

variable {n m G H A : Nat}
inductive Source where
  | feat | back | ann

def budget (s : Source) (G H A : Nat) :=
  match s with
  | .feat => G
  | .back => H
  | .ann => A

def bit (b : Bool) : Rat := if b then 1 else 0
def code (i : Fin n) (t : Bool) :=
  String.ofList (List.replicate (2*i.val+t.toNat) 'a')
def index (v : Fin n → Bool) (x : String) : Bool :=
  if h : x.length/2 < n then v ⟨x.length/2,h⟩ else false
def arm (x : String) : Bool := x.length % 2 == 1

theorem decode (v : Fin n → Bool) (i : Fin n) (t : Bool) :
    index v (code i t) = v i := by
  have e : (code i t).length / 2 = i.val := by
    cases t <;> simp [code] <;> omega
  simp [index,e,i.isLt]

theorem parity (i : Fin n) (t : Bool) : arm (code i t)=t := by
  cases t <;> simp [arm,code] <;> omega

def pub (n : Nat) (s : Source) : Panel n where
  text := code
  g x := match s with
    | .feat => 0
    | _ => bit (arm x)
  h _ := 0
  label _ _ := 0

def fx (s : Source) (b t : Bool) : Rat :=
  match s with
  | .feat => bit (b && t)
  | _ => bit t

def bg (s : Source) (b : Bool) : Rat :=
  match s with
  | .back => bit b
  | _ => 0

def surf (s : Source) (b : Bool) (x y : Rat) : Rat :=
  match s with
  | .feat => x
  | .back => if x+y ≤ 1 then 0 else x+y-1
  | .ann => if b then x else 0

def model (s : Source) (v : Fin n → Bool) : World n where
  toPanel := pub n s
  feature x := fx s (index v x) (arm x)
  background x := bg s (index v x)
  response i := surf s (v i)

theorem truth (s : Source) (v : Fin n → Bool) (i : Fin n) (t : Bool) :
    gold (model s v) i t = bit (v i && t) := by
  simp only [gold,model,pub,decode,parity]
  cases s <;> cases v i <;> cases t <;> decide +kernel

theorem checkVal (s : Source) (v : Fin n → Bool) (i : Fin n) (t : Bool) :
    rendered (model s v) i t = match s with
      | .ann => bit (v i && t)
      | _ => 0 := by
  simp only [rendered,model,pub,parity]
  cases s <;> cases v i <;> cases t <;> decide +kernel

theorem target (s : Source) (v : Fin n → Bool) :
    effect (model s v) = total (fun i => bit (v i)) / n := by
  unfold effect
  simp only [truth,Bool.and_true,Bool.and_false]
  have e (b : Bool) : bit b - bit false = bit b := by cases b <;> decide +kernel
  simp only [e]

theorem zero (n : Nat) : total (fun _ : Fin n => (0:Rat)) = 0 := by
  unfold total
  induction List.finRange n <;> simp_all <;> grind

def featcost (s : Source) (b t : Bool) : Rat :=
  match s with
  | .feat => if t then bit b else 0
  | _ => 0

def anncost (s : Source) (b t : Bool) : Rat :=
  match s with
  | .ann => if t then bit b else 0
  | _ => 0

theorem feasible (s : Source) (v : Fin n → Bool)
    (cap : total (fun i => bit (v i)) ≤ (budget s G H A : Rat)) :
    admissible (model s v) G H A := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i x y u r
    simp only [model,surf,unitRange] at *
    cases s <;> grind
  · intro i x y u z hx hy hu hz
    simp only [model,surf,unitRange,dist] at *
    cases s <;> grind
  · intro i
    have e : code i false ≠ code i true := by
      intro h
      have := congrArg arm h
      simp [parity] at this
    simp [model,pub,decode,e]
  · intro i t
    simp only [model,pub,decode,parity]
    unfold unitRange
    cases s <;> cases t <;> cases v i <;> decide +kernel
  · intro t
    have e (i : Fin n) : dist ((model s v).feature ((model s v).text i t))
        ((model s v).g ((model s v).text i t)) =
        featcost s (v i) t := by
      simp only [model,pub,decode,parity]
      cases s <;> cases t <;> cases v i <;> decide +kernel
    simp only [e]
    cases s <;> cases t <;> simp [budget,featcost,zero] at * <;> grind
  · have e (i : Fin n) : dist ((model s v).background ((model s v).text i false))
        ((model s v).h ((model s v).text i false)) = bg s (v i) := by
      simp only [model,pub,decode]
      cases s <;> cases v i <;> decide +kernel
    simp only [e]
    cases s <;> simp [budget,bg,zero] at * <;> grind
  · intro t
    have e (i : Fin n) : dist (rendered (model s v) i t) ((model s v).label i t) =
        anncost s (v i) t := by
      rw [checkVal]
      simp only [model,pub]
      cases s <;> cases t <;> cases v i <;> decide +kernel
    simp only [e]
    cases s <;> cases t <;> simp [budget,anncost,zero] at * <;> grind

def localReply (s : Source) (d : Design) (b : Bool) : Reply :=
  ⟨fun t => match s with
      | .ann => bit (b && t)
      | _ => 0,
    match d with
    | .annotation => none
    | .joint => some (fx s b, bg s b, fun t => bit (b && t))⟩

theorem localInfo (s : Source) (d : Design) (v : Fin n → Bool) (i : Fin n) :
    answer (model s v) d i = localReply s d (v i) := by
  have a : rendered (model s v) i = (localReply s d (v i)).checked := by
    funext t
    rw [checkVal]
    rfl
  have e : gold (model s v) i = fun t => bit (v i && t) := funext (truth s v i)
  unfold answer
  rw [a,e]
  cases d <;> simp only [model,pub,decode,parity,localReply]

inductive Reader (n : Nat) : Nat → Type where
  | stop {m : Nat} : Rat → Reader n m
  | ask {m : Nat} : Fin n → (Bool → Reader n m) → Reader n (m+1)

def read (v : Fin n → Bool) : {m : Nat} → Reader n m → Rat
  | _, .stop z => z
  | _, .ask i f => read v (f (v i))

def reduce (s : Source) (d : Design) : {m : Nat} → Plan n m → Reader n m
  | _, .stop z => .stop z
  | _, .ask i f => .ask i (fun b => reduce s d (f (localReply s d b)))

theorem simulate (s : Source) (d : Design) (v : Fin n → Bool) (p : Plan n m) :
    run (model s v) d p = read v (reduce s d p) := by
  induction p with
  | stop => rfl
  | ask i f ih => rw [run,localInfo,reduce,read,ih]

def meanLoss {k : Nat} (f : Fin k → Reader n m) (v : Fin n → Bool) :=
  total (fun j => (read v (f j) - total (fun i => bit (v i))/n)^2) / (k:Rat)

def Hard (n m b : Nat) (r : Rat) :=
  ∀ k : Nat, 0<k → ∀ f : Fin k → Reader n m,
    ∃ v : Fin n → Bool, total (fun i => bit (v i)) ≤ (b:Rat) ∧ r ≤ meanLoss f v

theorem liftRisk (s : Source) (d : Design) (e : Estimator n m) (v : Fin n → Bool) :
    risk d e (model s v) =
      meanLoss (fun j => reduce s d (e.choose (pub n s) j)) v := by
  unfold risk meanLoss
  simp only [simulate,target]
  rfl

theorem transfer (s : Source) (d : Design) (r : Rat)
    (hard : Hard n m (budget s G H A) r) (e : Estimator n m) :
    ∃ w : World n, admissible w G H A ∧ r ≤ risk d e w := by
  obtain ⟨v,hv,lo⟩ := hard e.seeds e.positive
    (fun j => reduce s d (e.choose (pub n s) j))
  exact ⟨model s v, feasible s v hv, by rw [liftRisk]; exact lo⟩
end Boundless.Curated.CS_H_CI_0089.Hidden
#print axioms Boundless.Curated.CS_H_CI_0089.Hidden.transfer

-- Unnormalized finite prior. l inert positions, r eligible positions,
-- and a,b positive predictive counts for eligible ones and zeros.
namespace Boundless.Curated.CS_H_CI_0089.Hidden
variable {n : Nat}
abbrev Bits (n : Nat) := Fin n → Bool

def put (v : Bits n) (i : Fin n) (x : Bool) : Bits n :=
  fun j => if j=i then x else v j

def urn (F : Bits n → Rat) : List (Fin n) → Bits n → Nat → Nat → Rat → Rat → Rat
  | [],v,_,_,_,_ => F v
  | i::xs,v,l,r,a,b =>
    l * urn F xs (put v i false) (l-1) r a b +
    (r:Rat)*a * urn F xs (put v i true) l (r-1) (a+1) b +
    (r:Rat)*b * urn F xs (put v i false) l (r-1) a (b+1)

theorem commute (v : Bits n) (i j : Fin n) (h : i≠j) (x y : Bool) :
    put (put v i x) j y = put (put v j y) i x := by
  funext k
  unfold put
  grind

theorem swap (F : Bits n → Rat) (i j : Fin n) (h : i≠j) (xs : List (Fin n))
    (v : Bits n) (l r : Nat) (a b : Rat) :
    urn F (i::j::xs) v l r a b = urn F (j::i::xs) v l r a b := by
  simp only [urn,commute v i j h]
  grind

theorem exchange (F : Bits n → Rat) {xs ys : List (Fin n)} (p : xs.Perm ys)
    (distinct : xs.Nodup) (v : Bits n) (l r : Nat) (a b : Rat) :
    urn F xs v l r a b = urn F ys v l r a b := by
  induction p generalizing v l r a b with
  | nil => rfl
  | cons i _ ih =>
    simp only [urn,ih (List.nodup_cons.mp distinct).2]
  | swap i j xs =>
    have h := (List.nodup_cons.mp distinct).1
    exact swap F _ _ (by grind) xs v l r a b
  | trans p _ ih jh => exact (ih distinct _ _ _ _ _).trans (jh (p.nodup_iff.mp distinct) _ _ _ _ _)

theorem restrict (F G : Bits n → Rat) (xs : List (Fin n)) (v : Bits n)
    (l r : Nat) (a b : Rat)
    (h : ∀ u : Bits n, (∀ i, i ∉ xs → u i=v i) → F u=G u) :
    urn F xs v l r a b = urn G xs v l r a b := by
  induction xs generalizing v l r a b with
  | nil => exact h v (by simp)
  | cons i xs ih =>
    have step (x : Bool) (l r : Nat) (a b : Rat) :
        urn F xs (put v i x) l r a b = urn G xs (put v i x) l r a b := by
      apply ih
      intro u hu
      apply h
      intro j hj
      rw [hu j (by grind)]
      unfold put
      grind
    simp only [urn,step]

-- Queries to an already known position may consume a fresh position and
-- ignore its value. Early stopping is handled by the same padding rule.
theorem pad {m : Nat} (p : Reader n (m+1)) (xs : List (Fin n))
    (v : Bits n) (nonempty : xs ≠ []) :
    ∃ i ∈ xs, ∃ next : Bool → Reader n m, ∀ u : Bits n,
      (∀ j, j ∉ xs → u j=v j) → read u p = read u (next (u i)) := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil xs nonempty
  cases p with
  | stop z => exact ⟨j,hj,fun _ => .stop z,fun _ _ => rfl⟩
  | ask i f =>
    by_cases e : i ∈ xs
    · exact ⟨i,e,f,fun _ _ => rfl⟩
    · refine ⟨j,hj,fun _ => f (v i),?_⟩
      intro u hu
      rw [read,hu i e]

def continuation (base : Nat → Nat → Rat → Rat → Rat) :
    Nat → Nat → Nat → Rat → Rat → Rat
  | 0,l,r,a,b => base l r a b
  | m+1,l,r,a,b =>
    l * continuation base m (l-1) r a b +
    (r:Rat)*a * continuation base m l (r-1) (a+1) b +
    (r:Rat)*b * continuation base m l (r-1) a (b+1)

theorem mulBound {x y z : Rat} (p : 0≤z) (h : x≤y) : z*x≤z*y := by
  have := Rat.mul_nonneg p (show 0≤y-x by grind)
  grind

theorem adaptive (F : Bits n → Rat → Rat) (base : Nat → Nat → Rat → Rat → Rat)
    (leaf : ∀ (xs : List (Fin n)) (v : Bits n) (l r : Nat) (a b z : Rat),
      xs.Nodup → xs.length=l+r → 0<a → 0<b →
      base l r a b ≤ urn (fun u => F u z) xs v l r a b)
    {m : Nat} (p : Reader n m) (xs : List (Fin n)) (v : Bits n)
    (l r : Nat) (a b : Rat) (nd : xs.Nodup) (len : xs.length=l+r)
    (cap : m≤xs.length) (pa : 0<a) (pb : 0<b) :
    continuation base m l r a b ≤ urn (fun u => F u (read u p)) xs v l r a b := by
  induction m generalizing xs v l r a b with
  | zero =>
    cases p with
    | stop z => exact leaf xs v l r a b z nd len pa pb
  | succ m ih =>
    obtain ⟨i,hi,f,hf⟩ := pad p xs v (by intro e; simp [e] at cap)
    let ys := xs.erase i
    have perm : xs.Perm (i::ys) := List.perm_cons_erase hi
    have sz := perm.length_eq
    rw [List.length_cons] at sz
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
    have one (x : Bool) (L R : Nat) (A B : Rat) (size : ys.length=L+R)
        (ha : 0<A) (hb : 0<B) :
        continuation base m L R A B ≤
        urn (fun u => F u (read u p)) ys (put v i x) L R A B := by
      rw [restrict _ (fun u => F u (read u (f x))) _ _ _ _ _ _ ?_]
      · exact ih (f x) ys _ L R A B unique size (by omega) ha hb
      · intro u hu
        have eq : u i=x := by rw [hu i fresh]; simp [put]
        rw [hf u ?_,eq]
        intro j hj
        have nj : j ∉ i::ys := fun h => hj (perm.mem_iff.mpr h)
        rw [hu j (by grind)]
        unfold put
        grind
    rw [exchange _ perm nd,urn,continuation]
    have inert : (l:Rat)*continuation base m (l-1) r a b ≤
        (l:Rat)*urn (fun u => F u (read u p)) ys (put v i false) (l-1) r a b := by
      by_cases z : l=0
      · simp [z]
      · exact mulBound (by grind) (one false _ _ _ _ (by omega) pa pb)
    by_cases z : r=0
    · subst r; simp at inert ⊢; grind
    · have h1 := mulBound (Rat.mul_nonneg (show 0≤(r:Rat) by grind) (show 0≤a by grind))
        (one true l (r-1) (a+1) b (by omega) (by grind) pb)
      have h0 := mulBound (Rat.mul_nonneg (show 0≤(r:Rat) by grind) (show 0≤b by grind))
        (one false l (r-1) a (b+1) (by omega) pa (by grind))
      grind

theorem updateMass (v : Bits n) (i : Fin n) (x : Bool) :
    total (fun j => bit (put v i x j)) = total (fun j => bit (v j)) - bit (v i) + bit x := by
  have h : i ∈ List.finRange n := by simp
  have p := List.perm_cons_erase h
  have a := List.nodup_cons.mp (p.nodup_iff.mp (List.nodup_finRange n))
  have perm {l k : List Rat} (e : l.Perm k) : l.sum=k.sum := by
    induction e with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.sum_cons]; grind
    | trans _ _ i j => exact i.trans j
  have eq : ((List.finRange n).erase i).map (fun j => bit (put v i x j)) =
      ((List.finRange n).erase i).map (fun j => bit (v j)) := by
    apply List.map_congr_left
    intro j hj
    have e : j ≠ i := by intro e; subst j; exact a.1 hj
    simp [put,e]
  unfold total
  rw [perm (p.map (fun j => bit (put v i x j))),perm (p.map (fun j => bit (v j)))]
  simp only [List.map_cons,List.sum_cons,eq]
  simp [put]
  grind

theorem strict {x y : Rat} (hx : 0<x) (hy : y<0) : x*y<0 := by
  have := Rat.mul_pos hx (show 0< -y by grind)
  grind

theorem negative (F : Bits n → Rat) (B : Rat)
    (neg : ∀ v, total (fun i => bit (v i)) ≤ B → F v < 0)
    (xs : List (Fin n)) (v : Bits n) (l r : Nat) (a b : Rat)
    (cap : total (fun i => bit (v i)) + r ≤ B)
    (len : xs.length=l+r) (pa : 0<a) (pb : 0<b) :
    urn F xs v l r a b < 0 := by
  induction xs generalizing v l r a b with
  | nil => rw [urn]; exact neg _ (by grind)
  | cons i xs ih =>
    rw [List.length_cons] at len
    have z : 0≤bit (v i) := by cases v i <;> decide +kernel
    have inert : (l:Rat)*urn F xs (put v i false) (l-1) r a b ≤ 0 := by
      by_cases e : l=0
      · simp [e]
      · have s := ih (put v i false) (l-1) r a b
          (by rw [updateMass,show bit false=0 by rfl]; grind) (by omega) pa pb
        have := strict (Rat.natCast_pos.mpr (show 0<l by omega)) s
        grind
    rw [urn]
    by_cases e : r=0
    · subst r
      have s := ih (put v i false) (l-1) 0 a b
        (by rw [updateMass,show bit false=0 by rfl]; grind) (by omega) pa pb
      have t := strict (Rat.natCast_pos.mpr (show 0<l by omega)) s
      simp
      grind
    · have pr := Rat.natCast_pos.mpr (show 0<r by omega)
      have sub : ((r-1:Nat):Rat)+1=(r:Rat) := by
        conv => rhs; rw [show r=r-1+1 by omega]
        simp
      have t := strict (Rat.mul_pos pr pa) (ih (put v i true) l (r-1) (a+1) b
        (by rw [updateMass,show bit true=1 by rfl]; grind) (by omega) (by grind) pb)
      have u := strict (Rat.mul_pos pr pb) (ih (put v i false) l (r-1) a (b+1)
        (by rw [updateMass,show bit false=0 by rfl]; grind) (by omega) pa (by grind))
      grind

theorem additive (F G : Bits n → Rat) (xs : List (Fin n)) (v : Bits n)
    (l r : Nat) (a b : Rat) :
    urn (fun u => F u+G u) xs v l r a b =
    urn F xs v l r a b + urn G xs v l r a b := by
  induction xs generalizing v l r a b with
  | nil => rfl
  | cons i xs ih => simp only [urn,ih]; grind

def excess (R : Rat) (v : Bits n) (z : Rat) :=
  (z-total (fun i => bit (v i))/n)^2-R

theorem fixedWorld (m B : Nat) (R : Rat) (cap : B≤n)
    (det : ∀ p : Reader n m, 0 ≤ urn (fun u => excess R u (read u p))
      (List.finRange n) (fun _ => false) (n-B) B 1 1) :
    Hard n m B R := by
  intro k hk f
  let D := fun (j : Fin k) (u : Bits n) => excess R u (read u (f j))
  let sum := fun (js : List (Fin k)) (u : Bits n) => (js.map (fun j => D j u)).sum
  have pos (js : List (Fin k)) :
      0 ≤ urn (sum js) (List.finRange n) (fun _ => false) (n-B) B 1 1 := by
    induction js with
    | nil =>
      have e (xs : List (Fin n)) (v : Bits n) (l r : Nat) (a b : Rat) :
          urn (sum []) xs v l r a b = 0 := by
        induction xs generalizing v l r a b with
        | nil => rfl
        | cons i xs ih => simp only [urn,ih]; grind
      rw [e]
      grind
    | cons j js ih =>
      change 0 ≤ urn (fun u => D j u + sum js u) _ _ _ _ _ _
      rw [additive]
      have dj : 0 ≤ urn (D j) (List.finRange n) (fun _ => false) (n-B) B 1 1 := det (f j)
      grind
  have scale (u : Bits n) :
      sum (List.finRange k) u = (k:Rat)*(meanLoss f u - R) := by
    let g := fun j => (read u (f j) - total (fun i => bit (u i))/n)^2
    have aux (js : List (Fin k)) :
        sum js u = (js.map g).sum - (js.length:Rat)*R := by
      induction js with
      | nil => simp [sum]; grind
      | cons j js ih =>
        change (g j-R)+sum js u = _
        rw [ih,List.map_cons,List.sum_cons,List.length_cons]
        simp
        grind
    rw [aux,List.length_finRange]
    change _ = (k:Rat)*(((List.finRange k).map g).sum/k-R)
    have := Rat.div_mul_cancel (a:=((List.finRange k).map g).sum)
      (show (k:Rat)≠0 by have := Rat.natCast_pos.mpr hk; grind)
    grind
  apply Classical.byContradiction
  intro no
  have neg (v : Bits n) (h : total (fun i => bit (v i)) ≤ (B:Rat)) :
      sum (List.finRange k) v < 0 := by
    rw [scale]
    apply strict (Rat.natCast_pos.mpr hk)
    have bad : ¬ R ≤ meanLoss f v := fun e => no ⟨v,h,e⟩
    grind
  have lt := negative _ _ neg (List.finRange n) (fun _ => false) (n-B) B 1 1
    (by change total (fun _ : Fin n => (0:Rat)) + B ≤ (B:Rat); rw [zero]; grind)
    (by rw [List.length_finRange]; omega) (by decide) (by decide)
  have := pos (List.finRange k)
  grind
theorem viaContinuation (m B : Nat) (R : Rat) (cap : B≤n) (hm : m≤n)
    (base : Nat → Nat → Rat → Rat → Rat)
    (leaf : ∀ (xs : List (Fin n)) (v : Bits n) (l r : Nat) (a b z : Rat),
      xs.Nodup → xs.length=l+r → 0<a → 0<b →
      base l r a b ≤ urn (fun u => excess R u z) xs v l r a b)
    (root : 0 ≤ continuation base m (n-B) B 1 1) :
    Hard n m B R := by
  apply fixedWorld m B R cap
  intro p
  have q := adaptive (excess R) base leaf p (List.finRange n) (fun _ => false)
    (n-B) B 1 1 (List.nodup_finRange n)
    (by rw [List.length_finRange]; omega) (by simpa using hm) (by decide) (by decide)
  grind
end Boundless.Curated.CS_H_CI_0089.Hidden
#print axioms Boundless.Curated.CS_H_CI_0089.Hidden.viaContinuation
-- Bin Huang (@benny108) with OpenAI Codex. CS-H-CI-0089.
namespace Audit
-- Given posterior weights a,b, r unseen eligible positions, predict unseen flips by z.
def risk (a b : Rat) : Nat → Rat → Rat
  | 0,z => z*z
  | r+1,z => (a*risk (a+1) b r (z-1) + b*risk a (b+1) r z)/(a+b)

def form (a b r z : Rat) :=
  let s := a+b
  ((s*z-r*a)^2*(s+1) + r*a*b*(s+r))/(s^2*(s+1))

theorem step (a b r z : Rat) (h : 0<a+b) :
    (a*form (a+1) b r (z-1)+b*form a (b+1) r z)/(a+b) = form a b (r+1) z := by
  unfold form
  simp only [show a+1+b=a+b+1 by grind,show a+(b+1)=a+b+1 by grind]
  have h1 : (a+b+1)^2*(a+b+1+1) ≠ 0 := by simp only [ne_eq, Rat.pow_succ, Rat.pow_zero, Rat.mul_eq_zero]; grind
  have h2 : (a+b)^2*(a+b+1) ≠ 0 := by simp only [ne_eq, Rat.pow_succ, Rat.pow_zero, Rat.mul_eq_zero]; grind
  have clear (x y z t d e : Rat) (hd : d ≠ 0) (he : e ≠ 0) (ht : t ≠ 0)
      (hxy : (a*x+b*y)*e=z*d*t) : (a*(x/d)+b*(y/d))/t=z/e := by
    have q : (a*(x/d)+b*(y/d))/t=(a*x+b*y)/(d*t) := by
      have : d*t ≠ 0 := by simp [ne_eq,Rat.mul_eq_zero,hd,ht]
      grind
    rw [q]
    have : d*t ≠ 0 := by simp [ne_eq,Rat.mul_eq_zero,hd,ht]
    grind
  apply clear _ _ _ _ _ _ h1 h2 (by grind)
  grind

theorem exactRisk (r : Nat) (a b z : Rat) (h : 0<a+b) :
    risk a b r z = form a b r z := by
  induction r generalizing a b z with
  | zero =>
    simp only [risk,form]
    have h2 : (a+b)^2*(a+b+1) ≠ 0 := by
      simp only [ne_eq,Rat.pow_succ,Rat.pow_zero,Rat.mul_eq_zero]
      grind
    grind
  | succ r ih =>
    rw [risk,ih _ _ _ (by grind),ih _ _ _ (by grind),step _ _ _ _ h]
    simp

-- Sum of the posterior products (x+1)(n-x+1), x=0,...,n.
def diag : Nat → Nat → Nat
  | 0,b => b
  | n+1,b => (n+2)*b + diag n (b+1)

theorem products (n b : Nat) :
    6*diag n b = (n+1)*(n+2)*(3*b+n) := by
  induction n generalizing b with
  | zero => simp [diag]; grind
  | succ n ih =>
    rw [diag]
    have := ih (b+1)
    grind

theorem gap (B h t : Rat) :
    (B-h)*(t+2)^2 - (B-t)*(h+2)*(t+2) + (B+2)*(h-t)*(h+2)
      = (B+2)*(h-t)^2 := by grind
end Audit
#print axioms Audit.exactRisk
#print axioms Audit.products
#print axioms Audit.gap

namespace Boundless.Curated.CS_H_CI_0089.Hidden
variable {n : Nat}
def fac : Nat → Rat
  | 0 => 1
  | k+1 => ((k:Rat)+1)*fac k
def rise : Nat → Rat → Rat
  | 0,_ => 1
  | k+1,s => s*rise k (s+1)
def outside (xs : List (Fin n)) (v : Bits n) :=
  total (fun i => bit (v i)) - (xs.map fun i => bit (v i)).sum
theorem shift (xs : List (Fin n)) (v : Bits n) (i : Fin n) (t : Bool) (h : i ∉ xs) :
    outside xs (put v i t) = outside (i::xs) v + bit t := by
  have e : xs.map (fun j => bit (put v i t j)) = xs.map (fun j => bit (v j)) := by
    apply List.map_congr_left
    intro j hj
    have q : j≠i := by grind
    simp [put,q]
  unfold outside
  rw [e,updateMass,List.map_cons,List.sum_cons]
  grind
theorem mix (a b X Y N R : Rat) (p : 0<a+b) :
    a*(X/N-R)+b*(Y/N-R)=(a+b)*(((a*X+b*Y)/(a+b))/N-R) := by
  have h := Rat.div_mul_cancel (a:=a*X+b*Y) (show a+b≠0 by grind)
  simp only [Rat.div_def] at *
  grind
theorem initial (z t N : Rat) (p : 0<N) :
    (z-t/N)^2=(z*N-t)*(z*N-t)/N^2 := by
  have h := Rat.div_mul_cancel (a:=t) (show N≠0 by grind)
  have g := Rat.div_mul_cancel (a:=(z*N-t)*(z*N-t)) (show N^2≠0 by simp [Rat.pow_succ,Rat.mul_eq_zero]; grind)
  grind
theorem terminal (R z : Rat) (hn : 0<(n:Rat)) (xs : List (Fin n)) (v : Bits n)
    (l r : Nat) (a b : Rat) (nd : xs.Nodup) (len : xs.length=l+r) (pa : 0<a) (pb : 0<b) :
    urn (fun u => excess R u z) xs v l r a b =
    fac xs.length * rise r (a+b) * (Audit.risk a b r (z*n-outside xs v)/(n:Rat)^2-R) := by
  induction xs generalizing v l r a b with
  | nil =>
    simp at len
    have hl : l=0 := by omega
    have hr : r=0 := by omega
    subst l r
    simp [urn,excess,outside,fac,rise,Audit.risk,initial z _ _ hn,Rat.one_mul]; grind
  | cons i xs ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    let F := fun u : Bits n => excess R u z
    let t := z*n-outside (i::xs) v
    let V := fac xs.length * rise r (a+b) * (Audit.risk a b r t/(n:Rat)^2-R)
    have h : (l:Rat)*urn F xs (put v i false) (l-1) r a b = (l:Rat)*V := by
      cases l with
      | zero => simp
      | succ k =>
        unfold F V t
        rw [ih _ _ _ _ _ nd' (by simp at len; omega) pa pb,shift _ _ _ _ ni]
        simp [bit,Rat.add_zero]
    have g : (r:Rat)*a*urn F xs (put v i true) l (r-1) (a+1) b +
        (r:Rat)*b*urn F xs (put v i false) l (r-1) a (b+1) = (r:Rat)*V := by
      cases r with
      | zero => simp [Rat.add_zero]
      | succ k =>
        have e : xs.length=l+k := by simp at len; omega
        unfold F V
        rw [Nat.succ_sub_one,ih _ _ _ _ _ nd' e (by grind) pb,
          ih _ _ _ _ _ nd' e pa (by grind),shift _ _ _ _ ni,shift _ _ _ _ ni,
          show z*n-(outside (i::xs) v+bit true)=t-1 by unfold t; simp [bit]; grind,
          show z*n-(outside (i::xs) v+bit false)=t by simp [t,bit,Rat.add_zero],
          rise,Audit.risk,show a+1+b=a+b+1 by grind,show a+(b+1)=a+b+1 by grind]
        have := mix a b (Audit.risk (a+1) b k (t-1)) (Audit.risk a (b+1) k t) ((n:Rat)^2) R (by grind)
        grind
    rw [urn,Rat.add_assoc,h,g,List.length_cons,fac]
    have eq : (xs.length:Rat)+1=(l:Rat)+r := by
      simpa using congrArg (fun k : Nat => (k:Rat)) len
    unfold V t
    grind
#print axioms terminal
theorem weights (l r : Nat) (s : Rat) (p : 0<s) : 0<fac l * rise r s := by
  apply Rat.mul_pos
  · induction l with
    | zero => simp [fac]; decide
    | succ k ih =>
      rw [fac]
      have : 0≤(k:Rat) := Rat.natCast_nonneg
      exact Rat.mul_pos (by grind) ih
  · induction r generalizing s with
    | zero => simp [rise]; decide
    | succ k ih => exact Rat.mul_pos p (ih _ (by grind))

def variance (r a b : Rat) := r*a*b*(a+b+r)/((a+b)^2*(a+b+1))
def base (n : Nat) (R : Rat) (l r : Nat) (a b : Rat) :=
  fac (l+r)*rise r (a+b)*(variance r a b/(n:Rat)^2-R)

theorem fracLe (x y d : Rat) (p : 0<d) (h : x≤y) : x/d≤y/d := by
  have := Rat.div_mul_cancel (a:=x) (show d≠0 by grind)
  have := Rat.div_mul_cancel (a:=y) (show d≠0 by grind)
  by_cases q : y/d<x/d
  · have := Rat.mul_lt_mul_of_pos_left q p
    grind
  · grind

theorem leaf (R : Rat) (hn : 0<(n:Rat)) (xs : List (Fin n)) (v : Bits n)
    (l r : Nat) (a b z : Rat) (nd : xs.Nodup) (len : xs.length=l+r) (pa : 0<a) (pb : 0<b) :
    base n R l r a b ≤ urn (fun u => excess R u z) xs v l r a b := by
  have p : 0<a+b := by grind
  rw [terminal R z hn xs v l r a b nd len pa pb,Audit.exactRisk _ _ _ _ p,len]
  unfold base
  apply mulBound (by have := weights (l+r) r (a+b) p; grind)
  suffices variance r a b/(n:Rat)^2 ≤ Audit.form a b r (z*n-outside xs v)/(n:Rat)^2 by grind
  apply fracLe _ _ _ (by have := Rat.mul_pos hn hn; grind)
  unfold Audit.form variance
  apply fracLe
  · have ps : 0<(a+b)^2 := by have := Rat.mul_pos p p; grind
    exact Rat.mul_pos ps (by grind)
  · have sq (x : Rat) : 0≤x^2 := by
      by_cases h : 0≤x
      · have := Rat.mul_nonneg h h; grind
      · have q : 0≤ -x := by grind
        have := Rat.mul_nonneg q q; grind
    have := Rat.mul_nonneg (sq ((a+b)*(z*n-outside xs v)-r*a)) (show 0≤a+b+1 by grind)
    grind
end Boundless.Curated.CS_H_CI_0089.Hidden
#print axioms Boundless.Curated.CS_H_CI_0089.Hidden.leaf
