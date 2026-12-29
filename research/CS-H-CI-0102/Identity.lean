import Folded

/- Appendix Q. Products, probabilities and randomized decisions are rational.
   Permutations preserve duplicate entries. Omission is by position. -/
namespace IdentityCost

abbrev Group := List Rat

def plus : Group → Rat
  | [] => 1
  | x::xs => ((1+x)/2)*plus xs

def minus : Group → Rat
  | [] => 1
  | x::xs => ((1-x)/2)*minus xs

def agree (xs : Group) := plus xs + minus xs

def dropOne : Group → List Group
  | [] => []
  | x::xs => xs :: (dropOne xs).map (x :: ·)

def n : List Group → Rat
  | [] => 0
  | _::xs => 1 + n xs

def total : List Group → Rat
  | [] => 0
  | x::xs => agree x + total xs

def mean (xs : Group) := total (dropOne xs) / n (dropOne xs)

theorem prodPerm {xs ys : Group} (p : xs.Perm ys) :
    plus xs = plus ys ∧ minus xs = minus ys := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp only [plus,minus,ih.1,ih.2,and_self]
  | swap => simp only [plus,minus]; grind
  | trans _ _ u v => exact ⟨u.1.trans v.1,u.2.trans v.2⟩

theorem dropOnes {xs zs : Group} (h : zs ∈ dropOne xs) :
    ∃ y, xs.Perm (y::zs) := by
  induction xs generalizing zs with
  | nil => simp [dropOne] at h
  | cons x xs ih =>
    rw [dropOne] at h
    rcases List.mem_cons.mp h with e|m
    · subst zs; exact ⟨x,.refl _⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      obtain ⟨y,p⟩ := ih hz
      exact ⟨y,(p.cons x).trans (.swap y x z)⟩

theorem occurs {xs : Group} {y : Rat} (h : y ∈ xs) :
    ∃ zs ∈ dropOne xs, xs.Perm (y::zs) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e|m
    · subst y; exact ⟨xs,by simp [dropOne],.refl _⟩
    · obtain ⟨zs,hz,p⟩ := ih m
      exact ⟨x::zs,by simp [dropOne,hz],(p.cons x).trans (.swap y x zs)⟩

def positive (xs : Group) := ∀ x ∈ xs, 0 < x ∧ x ≤ 1

theorem prodBounds {xs} (v : positive xs) :
    0 ≤ minus xs ∧ 0 < plus xs ∧ minus xs ≤ plus xs ∧
    (xs ≠ [] → minus xs < plus xs) := by
  induction xs with
  | nil => simp only [minus,plus]; grind
  | cons x xs ih =>
    obtain ⟨u,w⟩ := v x (by simp)
    obtain ⟨a,b,c,_⟩ := ih (fun z hz => v z (by simp [hz]))
    have e := Rat.mul_nonneg (show 0 ≤ (1-x)/2 by grind) a
    have f := Rat.mul_pos u b
    have g := Rat.mul_nonneg (show 0 ≤ x by grind) a
    simp only [minus,plus]
    grind

-- Probabilities q_i of just one dissent differ by the same amount
-- as the corresponding leave-one-out unanimity probabilities.
theorem diff (x y : Rat) (zs : Group) :
    (agree (y::zs)-agree (x::y::zs)) - (agree (x::zs)-agree (x::y::zs)) =
    (y-x)/2 * (plus zs-minus zs) := by
  simp only [agree,plus,minus]
  grind

theorem compareDrop {x y : Rat} {ys zs : Group}
    (p : ys.Perm (y::zs)) (v : positive ys) (l : 2 ≤ ys.length) (h : x ≤ y) :
    agree (x::zs) ≤ agree ys ∧ (x < y → agree (x::zs) < agree ys) := by
  have z : zs ≠ [] := by
    have a := p.length_eq
    intro hz; subst zs; simp at a; omega
  have q : positive zs := fun t ht => v t (p.mem_iff.mpr (by simp [ht]))
  have pos : 0 < plus zs - minus zs := by have := (prodBounds q).2.2.2 z; grind
  have e : agree ys = agree (y::zs) := by rw [agree,agree,(prodPerm p).1,(prodPerm p).2]
  have d := diff x y zs
  have w := Rat.mul_nonneg (show 0 ≤ (y-x)/2 by grind) (show 0 ≤ plus zs-minus zs by grind)
  constructor
  · grind
  · intro lt
    have := Rat.mul_pos (show 0 < (y-x)/2 by grind) pos
    grind

theorem nNonneg (xs : List Group) : 0 ≤ n xs := by
  induction xs <;> simp only [n] <;> grind

theorem aggregate (xs : List Group) (b : Rat) (h : ∀ z ∈ xs, agree z ≤ b) :
    total xs ≤ b*n xs ∧ ((∃ z ∈ xs, agree z < b) → total xs < b*n xs) := by
  induction xs with
  | nil => simp only [total,n]; grind
  | cons a xs ih =>
    obtain ⟨u,w⟩ := ih (fun z hz => h z (by simp [hz]))
    have e := h a (by simp)
    simp only [total,n]
    constructor
    · grind
    · rintro ⟨z,hz,lt⟩
      rcases List.mem_cons.mp hz with rfl|m
      · grind
      · have := w ⟨z,m,lt⟩; grind

theorem weakest {x : Rat} {ys : Group} (v : positive ys) (l : 2 ≤ ys.length)
    (h : ∀ y ∈ ys, x ≤ y) (unequal : ∃ y ∈ ys, x < y) :
    mean (x::ys) < agree ys := by
  have ub : ∀ z ∈ dropOne (x::ys), agree z ≤ agree ys := by
    intro z hz
    rw [dropOne] at hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact Rat.le_refl
    · obtain ⟨zs,hMem,rfl⟩ := List.mem_map.mp m
      obtain ⟨y,p⟩ := dropOnes hMem
      exact (compareDrop p v l (h y (p.mem_iff.mpr (by simp)))).1
  obtain ⟨y,hy,lt⟩ := unequal
  obtain ⟨zs,hz,p⟩ := occurs hy
  have b := (compareDrop p v l (h y hy)).2 lt
  have s := (aggregate _ _ ub).2 ⟨x::zs,by simp [dropOne,hz],b⟩
  have a : 0 < n (dropOne (x::ys)) := by
    rw [dropOne,n]
    have := nNonneg ((dropOne ys).map (x :: ·))
    grind
  apply Rat.lt_of_mul_lt_mul_right _ (show 0 ≤ n (dropOne (x::ys)) by grind)
  unfold mean
  rw [Rat.div_mul_cancel (by grind)]
  exact s

theorem meanCap {c : Rat} {ys : Group} (same : ∀ y ∈ ys, y = c) :
    mean (c::ys) = agree ys := by
  have identical : ∀ z ∈ dropOne (c::ys), agree z = agree ys := by
    intro z hz
    rw [dropOne] at hz
    rcases List.mem_cons.mp hz with rfl|m
    · rfl
    · obtain ⟨zs,hMem,rfl⟩ := List.mem_map.mp m
      obtain ⟨y,p⟩ := dropOnes hMem
      have eq := same y (p.mem_iff.mpr (by simp))
      subst y
      rw [agree,agree,(prodPerm p).1,(prodPerm p).2]
  have aux (vs : List Group) (h : ∀ z ∈ vs, agree z = agree ys) :
      total vs = agree ys * n vs := by
    induction vs with
    | nil => simp only [total,n]; grind
    | cons v vs ih =>
      have e := h v (by simp)
      have u := ih (fun z hz => h z (by simp [hz]))
      rw [total,n,e,u]
      grind
  have a : 0 < n (dropOne (c::ys)) := by
    rw [dropOne,n]
    have := nNonneg ((dropOne ys).map (c :: ·))
    grind
  have s := aux _ identical
  have u : mean (c::ys) * n (dropOne (c::ys)) = total (dropOne (c::ys)) :=
    Rat.div_mul_cancel (by grind)
  have w := Rat.le_of_mul_le_mul_right
    (show mean (c::ys) * n (dropOne (c::ys)) ≤ agree ys * n (dropOne (c::ys)) by grind) a
  have t := Rat.le_of_mul_le_mul_right
    (show agree ys * n (dropOne (c::ys)) ≤ mean (c::ys) * n (dropOne (c::ys)) by grind) a
  grind

-- On unanimity in all other groups, mix the full group and a subset.
-- The random omission averages over all positions including duplicates.
def chosen (x : Rat) (ys : Group) (t : Rat) :=
  (1-t)*agree (x::ys) + t*agree ys
def hidden (x : Rat) (ys : Group) (t : Rat) :=
  (1-t)*agree (x::ys) + t*mean (x::ys)

theorem refineCell {x c t e : Rat} {ys caps : Group}
    (v : positive ys) (l : 2 ≤ ys.length) (h : ∀ y ∈ ys, x ≤ y)
    (unequal : ∃ y ∈ ys, x < y) (same : ∀ y ∈ caps, y = c)
    (ht : 0 < t) (he : 0 < e) (commonNull commonAlt nullE : Rat) :
    commonNull + nullE * hidden c caps t = commonNull + nullE * chosen c caps t ∧
    commonAlt + e * hidden x ys t < commonAlt + e * chosen x ys t ∧
    e * (chosen x ys t - hidden x ys t) = e*t*(agree ys - mean (x::ys)) := by
  have a := weakest v l h unequal
  have b := Rat.mul_pos (Rat.mul_pos he ht)
    (show 0 < agree ys - mean (x::ys) by grind)
  unfold chosen hidden
  rw [meanCap same]
  grind

namespace Six
open Folded
abbrev Rule := List Bool → Rat
def legal (f : Rule) := ∀ z, 0 ≤ f z ∧ f z ≤ 1

-- An arbitrary test gets the ordered vector, including the weak position.
def ev : Group → Rule → Rat
  | [], f => f []
  | x::xs, f => ((1+x)*ev xs (fun z => f (true::z)) +
                  (1-x)*ev xs (fun z => f (false::z)))/2

def count (f : Int → Rat) : Int → Rule
  | k, [] => f k
  | k, true::zs => count f (k+1) zs
  | k, false::zs => count f (k-1) zs

theorem reduce (xs : Group) (f : Int → Rat) (k : Int) :
    ev xs (count f k) = walk xs f k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [ev,count,walk,ih]

theorem legalCount {f : Int → Rat} (b : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (k : Int) :
    legal (count f k) := by
  intro z
  induction z generalizing k with
  | nil => exact b k
  | cons x xs ih =>
    cases x
    · exact ih (k-1)
    · exact ih (k+1)

def tailTargets : Group := [1/2,1/2,1/2,1/2,1/2]
def ds : Group := 1/10 :: tailTargets
def nulls : Group := [0,0,0,0,0,0]
def opp (xs : Group) := xs.map (fun x => -x)
def uni (m : Nat) (k : Int) : Rat := if m ≤ k.natAbs then 1 else 0
def foldedRule (k : Int) := (9*uni 6 k + uni 4 k)/10
def fullRule (z : List Bool) :=
  (2*count (uni 6) 0 z + 3*count (uni 5) 0 z.tail)/5

theorem uBound (m : Nat) (k : Int) : 0 ≤ uni m k ∧ uni m k ≤ 1 := by
  unfold uni; split <;> grind

theorem radialU (m : Nat) : radial (uni m) := by
  constructor
  · intro k; simp [uni]
  · intro k hk
    unfold uni
    split <;> split <;> first | omega | grind

theorem radialF : radial foldedRule := by
  constructor
  · intro k; simp only [foldedRule,(radialU 6).1,(radialU 4).1]
  · intro k hk
    have a := (radialU 6).2 k hk
    have b := (radialU 4).2 k hk
    unfold foldedRule; grind

theorem fullLegal : legal fullRule := by
  intro z
  have a := legalCount (uBound 6) 0 z
  have b := legalCount (uBound 5) 0 z.tail
  unfold fullRule; grind

theorem foldedLegal (k : Int) : 0 ≤ foldedRule k ∧ foldedRule k ≤ 1 := by
  have a := uBound 6 k
  have b := uBound 4 k
  unfold foldedRule; grind

theorem lin (xs : Group) (f g : Rule) :
    ev xs (fun z => (2*f z + 3*g z)/5) = (2*ev xs f+3*ev xs g)/5 := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [ev,ev,ev,ih,ih]
    grind

theorem fullEv (xs : Group) :
    ev xs fullRule =
    (2*walk xs (uni 6) 0 + 3*walk xs.tail (uni 5) 0)/5 := by
  unfold fullRule
  rw [lin,reduce]
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [List.tail_cons,ev,reduce]
    grind

theorem monotone {xs ys : Group} (u : common xs ys) {f : Int → Rat} (r : radial f) :
    walk xs f 0 ≤ walk ys f 0 := by
  rcases u with u|u
  · exact increasing u r 0 (by decide)
  · have m := increasing u r 0 (by decide)
    have e := reflect ys r 0
    rw [show -(0:Int) = 0 from rfl] at e
    rw [e] at m
    exact m

theorem rest {ys : Group} (u : common ds ys) : common ds.tail ys.tail := by
  cases ys with
  | nil =>
    rcases u with u|u <;> cases u
  | cons y ys =>
    rcases u with u|u
    · cases u with | cons _ h => exact Or.inl h
    · cases u with | cons _ h => exact Or.inr h

theorem fullWorst (ys : Group) (u : common ds ys) :
    ev ds fullRule ≤ ev ys fullRule := by
  rw [fullEv,fullEv]
  have a := monotone u (radialU 6)
  have b := monotone (rest u) (radialU 5)
  grind

theorem countWorst (ys : Group) (u : common ds ys) :
    ev ds (count foldedRule 0) ≤ ev ys (count foldedRule 0) := by
  rw [reduce,reduce]
  exact monotone u radialF

set_option maxHeartbeats 2000000 in
theorem exactEndpoints :
    ev nulls fullRule = 1/20 ∧ ev ds fullRule = 5001/25600 ∧
    ev nulls (count foldedRule 0) = 1/20 ∧
    ev ds (count foldedRule 0) = 4201/25600 := by
  rw [fullEv,fullEv,reduce,reduce]
  decide +kernel

-- Accumulate the positive part of the alternative mixture density minus
-- the multiplier, integrated against the fair signs. The two densities
-- are updated separately as we descend through all ordered outcomes.
def fair (xs : Group) := xs.map (fun _ => (0:Rat))
def charge : Group → Rat → Rat → Rat → Rat
  | [], a, b, k => max 0 ((a+b)/2-k)
  | x::xs, a, b, k =>
      (charge xs (a*(1+x)) (b*(1-x)) k +
       charge xs (a*(1-x)) (b*(1+x)) k)/2

theorem chargeBound (xs : Group) (a b k : Rat) (f : Rule) (h : legal f) :
    (a*ev xs f + b*ev (opp xs) f)/2 - k*ev (fair xs) f ≤ charge xs a b k := by
  induction xs generalizing a b f with
  | nil =>
    have v := h []
    simp only [ev,opp,fair,List.map_nil,charge,Rat.max_def]
    split
    · next e =>
      have w := Rat.mul_nonneg e (show 0 ≤ 1-f [] by grind)
      grind
    · next e =>
      have w := Rat.mul_nonneg (show 0 ≤ k-(a+b)/2 by grind) v.1
      grind
  | cons x xs ih =>
    have p := ih (a*(1+x)) (b*(1-x)) (fun z => f (true::z)) (fun z => h _)
    have q := ih (a*(1-x)) (b*(1+x)) (fun z => f (false::z)) (fun z => h _)
    simp only [ev,opp,fair,List.map_cons,charge] at p q ⊢
    grind

set_option maxHeartbeats 2000000 in
theorem dualValue :
    charge ds 1 1 (1099/320) + 1099/320 * (1/20) = 5001/25600 := by
  decide +kernel

theorem fullUpper {f : Rule} (h : legal f) (s : ev nulls f ≤ 1/20) :
    (ev ds f + ev (opp ds) f)/2 ≤ 5001/25600 := by
  have v := chargeBound ds 1 1 (1099/320) f h
  rw [show fair ds = nulls from rfl] at v
  have a := dualValue
  grind

-- The four action probabilities are arbitrary. The bound is for every
-- folded test, including ones that are not monotone in the count.
set_option maxHeartbeats 1000000 in
theorem countUpper {f : Int → Rat} (symm : ∀ k, f (-k) = f k)
    (h : ∀ k, 0 ≤ f k ∧ f k ≤ 1)
    (s : ev nulls (count f 0) ≤ 1/20) :
    ev ds (count f 0) ≤ 4201/25600 := by
  rw [reduce] at s ⊢
  have a := h 0
  have b := h 2
  have c := h 4
  have d := h 6
  have y := symm 2
  have z := symm 4
  have w := symm 6
  simp only [ds,tailTargets,nulls,walk] at s ⊢
  grind

-- One Boolean for the assignment, one for the label. A positive sign
-- means that the assignment and the label agree.
abbrev Obs := Bool × Bool
abbrev Raw := List Obs → Rat
def admissible (f : Raw) := ∀ z, 0 ≤ f z ∧ f z ≤ 1
def sign (o : Obs) := o.1 == o.2
def liftTest (f : Rule) : Raw := fun z => f (z.map sign)

def rawEv : List Pair → Raw → Rat
  | [], f => f []
  | p::ps, f =>
    (p.2 * rawEv ps (fun z => f ((true,true)::z)) +
    (1-p.2) * rawEv ps (fun z => f ((true,false)::z)) +
    p.1 * rawEv ps (fun z => f ((false,true)::z)) +
    (1-p.1) * rawEv ps (fun z => f ((false,false)::z)))/2

theorem liftLaw (ps : List Pair) (f : Rule) :
    rawEv ps (liftTest f) = ev (ps.map gap) f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    have a := ih (fun z => f (true::z))
    have b := ih (fun z => f (false::z))
    simp only [liftTest,rawEv,List.map_cons,ev,gap,sign] at a b ⊢
    simp at a b ⊢
    unfold liftTest at a b
    grind

def conditional : List Bool → Raw → Rat
  | [], f => f []
  | b::bs, f =>
    (conditional bs (fun z => f ((true,b)::z)) +
     conditional bs (fun z => f ((false,!b)::z)))/2

theorem half (xs : Group) (f g : Rule) :
    ev xs (fun z => (f z+g z)/2) = (ev xs f+ev xs g)/2 := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih => rw [ev,ev,ev,ih,ih]; grind

def average (f : Raw) : Rule := fun z => conditional z f

theorem averageLegal {f : Raw} (h : admissible f) : legal (average f) := by
  intro z
  unfold average
  induction z generalizing f with
  | nil => exact h []
  | cons b bs ih =>
    have a := ih (f := fun z => f ((true,b)::z)) (fun z => h _)
    have c := ih (f := fun z => f ((false,!b)::z)) (fun z => h _)
    rw [conditional]
    grind

theorem averageLaw (xs : Group) (f : Raw) :
    rawEv (xs.map centered) f = ev xs (average f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,rawEv,ih,ih,ih,ih,ev]
    simp only [centered,average,conditional,Bool.not_true,Bool.not_false,half]
    unfold average
    grind

def sample (ps : List Pair) (xs : Group) := feasible [ps] ∧ ps.map gap = xs
def null (ps : List Pair) := sample ps nulls
def alternative (ps : List Pair) := feasible [ps] ∧ common ds (ps.map gap)

theorem centeredSample {xs : Group} (h : validBlock xs) :
    sample (xs.map centered) xs := by
  have a := feasibleCentered (b := [xs]) (by
    intro x hx
    simp at hx
    exact hx ▸ h)
  have b := centeredEffects [xs]
  simp only [effects,centeredPanel,List.map_cons,List.map_nil,List.cons.injEq] at a b
  exact ⟨a,b.1⟩

theorem posSelf : Each target ds ds := by
  unfold ds tailTargets
  repeat' first | apply Each.cons | apply Each.nil | decide +kernel
  all_goals unfold target; decide +kernel

theorem validNull : validBlock nulls := by
  intro t ht
  simp [nulls] at ht
  subst t
  decide

theorem boundary :
    null (nulls.map centered) ∧ alternative (ds.map centered) ∧
    alternative ((opp ds).map centered) := by
  have h := (targetValid posSelf).1
  have neg : validBlock (opp ds) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := h y hy
    grind
  have p := centeredSample h
  have q := centeredSample neg
  refine ⟨centeredSample validNull,⟨p.1,Or.inl ?_⟩,⟨q.1,Or.inr ?_⟩⟩
  · rw [p.2]; exact posSelf
  · rw [q.2]
    have e : (opp ds).map (fun t => -t) = ds := by decide +kernel
    rw [e]; exact posSelf

def controls (f : Raw) (power : Rat) :=
  admissible f ∧ (∀ ps, null ps → rawEv ps f ≤ 1/20) ∧
  (∀ ps, alternative ps → power ≤ rawEv ps f)

def usesCount (f : Raw) := ∃ g : Int → Rat,
  (∀ k, g (-k) = g k) ∧ (∀ k, 0 ≤ g k ∧ g k ≤ 1) ∧ f = liftTest (count g 0)

def optimum (allowed : Raw → Prop) (power : Rat) :=
  (∃ f, allowed f ∧ controls f power) ∧
  ∀ f p, allowed f → controls f p → p ≤ power

theorem witness {f : Rule} {p : Rat} (h : legal f)
    (s : ev nulls f = 1/20) (a : ev ds f = p)
    (w : ∀ ys, common ds ys → ev ds f ≤ ev ys f) : controls (liftTest f) p := by
  refine ⟨fun z => h _,?_,?_⟩
  · intro ps u; rw [liftLaw,u.2,s]; exact Rat.le_refl
  · intro ps u; rw [liftLaw,← a]; exact w _ u.2

theorem fullOptimum : optimum (fun _ => True) (5001/25600) := by
  obtain ⟨s,a,_⟩ := exactEndpoints
  refine ⟨⟨_,trivial,witness fullLegal s a fullWorst⟩,?_⟩
  intro f p _ h
  obtain ⟨u,v,w⟩ := boundary
  have b := h.2.1 _ u
  have c := h.2.2 _ v
  have d := h.2.2 _ w
  rw [averageLaw] at b c d
  have bound := fullUpper (averageLegal h.1) b
  grind

theorem foldedOptimum : optimum usesCount (4201/25600) := by
  obtain ⟨_,_,s,a⟩ := exactEndpoints
  refine ⟨⟨_,⟨foldedRule,radialF.1,foldedLegal,rfl⟩,
    witness (legalCount foldedLegal 0) s a countWorst⟩,?_⟩
  rintro f p ⟨g,sym,b,rfl⟩ h
  obtain ⟨u,v,_⟩ := boundary
  have i := h.2.1 _ u
  have j := h.2.2 _ v
  rw [liftLaw,u.2] at i
  rw [liftLaw,(centeredSample (targetValid posSelf).1).2] at j
  have := countUpper sym b i
  grind

theorem exactGap : ∃ p q : Rat, optimum (fun _ => True) p ∧ optimum usesCount q ∧
    p - q = 1/32 :=
  ⟨5001/25600,4201/25600,fullOptimum,foldedOptimum,by decide +kernel⟩

end Six

#print axioms diff
#print axioms weakest
#print axioms meanCap
#print axioms refineCell
#print axioms Six.fullOptimum
#print axioms Six.foldedOptimum
#print axioms Six.exactGap
end IdentityCost
