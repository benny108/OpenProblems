import Init

/- Appendix P. Deterministic comparison of the two information measures.
   All sums run over positions, with repeats allowed. No floating point,
   division by a peer mass, or positivity assumption on target gaps. -/
namespace CountInfo

structure Pair where
  d : Rat
  e : Rat
  lo : 0 ≤ e
  ord : e ≤ d
  hi : d ≤ 1

abbrev Group := List Pair
def sum {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x::xs => f x + sum f xs
def size (g : Group) := sum (fun _ => 1) g
def sq (x : Rat) := x*x
def rise (x : Pair) := x.d-x.e
def mass (g : Group) := sum (fun x => sq x.d) g
def budget (g : Group) := size g + sq (sum Pair.d g)
def denom (g : Group) := size g * budget g

def edges (f : Pair → Rat) : Group → Rat
  | [] => 0
  | x::xs => f x * sum f xs + edges f xs
def gap (g : Group) := edges Pair.d g - edges Pair.e g
def peer (g : Group) (x : Pair) := sum Pair.d g - x.d
def term (g : Group) (x : Pair) := rise x * peer g x
def infoAt (g : Group) (x : Pair) :=
  sq (rise x) * min 1 (mass g - sq x.d)
def full (g : Group) := sum (infoAt g) g
def folded (g : Group) := sq (gap g) / denom g

theorem pos (x : Pair) : 0 ≤ x.d ∧ 0 ≤ rise x := by
  have := x.lo
  have := x.ord
  unfold rise
  grind

theorem square (x : Rat) : 0 ≤ sq x := by
  unfold sq
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have a := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem times {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a*c ≤ b*c := by
  have := Rat.mul_nonneg (show 0 ≤ b-a by grind) hc
  grind

theorem squares {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : sq a ≤ sq b := by
  have k := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b+a by grind)
  unfold sq
  grind

theorem addBounds {α : Type} (f g : α → Rat) (a b : Rat) (xs : List α)
    (h : ∀ x ∈ xs, a*f x ≤ b*g x) : a*sum f xs ≤ b*sum g xs := by
  induction xs with
  | nil => simp only [sum]; grind
  | cons x xs ih =>
    have s := h x (by simp)
    have t := ih (fun y hy => h y (by simp [hy]))
    simp only [sum]
    grind

theorem totals (g : Group) :
    0 ≤ size g ∧ 0 ≤ sum Pair.e g ∧ sum Pair.e g ≤ sum Pair.d g ∧
    0 ≤ mass g ∧ mass g ≤ sq (sum Pair.d g) ∧ 0 ≤ gap g := by
  induction g with
  | nil => simp only [size,sum,mass,sq,gap,edges]; grind
  | cons x xs ih =>
    obtain ⟨a,b,c,t,u,v⟩ := ih
    have i := x.lo
    have j := x.ord
    have k := (pos x).1
    have l := Rat.mul_nonneg k (show 0 ≤ sum Pair.d xs by grind)
    have n := times j b
    have p := times c k
    have w := square x.d
    simp only [size,sum,mass,sq,gap,edges] at *
    grind

theorem cauchy (f : Pair → Rat) (xs : Group) :
    sq (sum f xs) ≤ size xs * sum (fun x => sq (f x)) xs := by
  have aux (a b : Rat) (ys : Group) :
      0 ≤ size ys * sq a - 2*a*b*sum f ys + sq b*sum (fun x => sq (f x)) ys := by
    induction ys with
    | nil => simp only [size,sum]; grind
    | cons y ys ih =>
      have v := square (a-b*f y)
      simp only [size,sum,sq] at *
      grind
  have t := aux (sum f xs) (size xs) xs
  rcases xs with _|⟨x,xs⟩
  · simp only [sum,size,sq]; grind
  · have s : 0 < size (x::xs) := by
      have a := (totals xs).1
      simp only [size,sum] at *
      grind
    apply Rat.le_of_mul_le_mul_left _ s
    unfold sq at *
    grind

-- Remove one occurrence without assuming distinct parameters.
theorem removeOne {x : Pair} {g : Group} (hx : x ∈ g) :
    ∃ ys : Group, size g = 1+size ys ∧ mass g = sq x.d+mass ys ∧
      (∀ f : Pair → Rat, sum f g = f x+sum f ys) ∧
      (∀ f : Pair → Rat, edges f g = f x * sum f ys + edges f ys) := by
  induction g with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h|h
    · subst x
      exact ⟨ys,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
    · obtain ⟨zs,a,b,c,d⟩ := ih h
      refine ⟨y::zs,?_,?_,?_,?_⟩
      · simp only [size,sum] at a ⊢; grind
      · simp only [mass,sum] at b ⊢; grind
      · intro f; simp only [sum,c]; grind
      · intro f; simp only [edges,sum,c,d]; grind

theorem rowBounds (g : Group) (x : Pair) (hx : x ∈ g) :
    0 ≤ term g x ∧ term g x ≤ gap g ∧
    0 ≤ infoAt g x ∧
    sq (peer g x) ≤ budget g * min 1 (mass g - sq x.d) := by
  obtain ⟨ys,a,b,c,d⟩ := removeOne hx
  obtain ⟨i,j,k,l,_,v⟩ := totals ys
  have p := (pos x).1
  have q := (pos x).2
  have w := Rat.mul_nonneg q (show 0 ≤ sum Pair.d ys by grind)
  have z := times k x.lo
  have M : mass g - sq x.d = mass ys := by grind
  have F : peer g x = sum Pair.d ys := by unfold peer; rw [c]; grind
  have r : 0 ≤ min 1 (mass g - sq x.d) := by rw [M,Rat.min_def]; split <;> grind
  refine ⟨?_,?_,Rat.mul_nonneg (square (rise x)) r,?_⟩
  · unfold term; rw [F]; exact w
  · unfold term gap; rw [F,d,d]; unfold gap at v; unfold rise; grind
  · rw [F,M,Rat.min_def]
    unfold budget
    split
    · have u := squares (show 0 ≤ sum Pair.d ys by grind)
        (show sum Pair.d ys ≤ sum Pair.d g by rw [c]; grind)
      grind
    · have u : sq (sum Pair.d ys) ≤ size ys * mass ys := cauchy Pair.d ys
      have z' := Rat.mul_nonneg (square (sum Pair.d g)) l
      rw [a]
      grind

theorem splitTerm (x : Pair) (xs : Group) :
    sum (term (x::xs)) (x::xs) = rise x * sum Pair.d xs +
      x.d * (sum Pair.d xs - sum Pair.e xs) + sum (term xs) xs := by
  have lift (ys : Group) : sum (term (x::xs)) ys =
      x.d * (sum Pair.d ys - sum Pair.e ys) + sum (term xs) ys := by
    induction ys with
    | nil => simp only [sum]; grind
    | cons y ys ih =>
      simp only [sum,ih]
      unfold term peer rise
      simp only [sum]
      grind
  rw [sum,lift]
  unfold term peer
  simp only [sum]
  grind

theorem sandwich (g : Group) :
    gap g ≤ sum (term g) g ∧ sum (term g) g ≤ 2*gap g := by
  induction g with
  | nil => simp only [gap,sum,edges]; grind
  | cons x xs ih =>
    obtain ⟨_,b,c,_⟩ := totals xs
    have t : 0 ≤ sum Pair.d xs - sum Pair.e xs := by grind
    have h := Rat.mul_nonneg (pos x).2 t
    have j := Rat.mul_nonneg x.lo t
    have k := Rat.mul_nonneg (pos x).2 b
    rw [splitTerm]
    simp only [gap,edges,rise] at *
    grind

theorem reversePeer (m A p t : Rat) (hm : 0 ≤ m) (hA : 0 ≤ A)
    (ha : A ≤ 1+p) (ht : 0 ≤ t) (h1 : t ≤ 1) (h2 : t ≤ sq p) :
    (m+sq A)*t ≤ (m+4)*sq p := by
  have h := times h2 hm
  by_cases small : p ≤ 1
  · have b := times (squares hA (show A ≤ 2 by grind)) ht
    unfold sq at *
    grind
  · have b := squares hA (show A ≤ 2*p by grind)
    have c := times h1 (square A)
    unfold sq at *
    grind

theorem reverseRow (g : Group) (x : Pair) (hx : x ∈ g) :
    budget g * infoAt g x ≤ (size g + 4) * sq (term g x) := by
  obtain ⟨ys,a,b,c,_⟩ := removeOne hx
  obtain ⟨_,j,k,l,u,_⟩ := totals ys
  have M : mass g - sq x.d = mass ys := by grind
  have F : peer g x = sum Pair.d ys := by unfold peer; rw [c]; grind
  have p := (pos x).1
  have q := x.hi
  have s : sum Pair.d g = x.d + sum Pair.d ys := c Pair.d
  have r : 0 ≤ min 1 (mass ys) ∧ min 1 (mass ys) ≤ 1 ∧
      min 1 (mass ys) ≤ sq (sum Pair.d ys) := by rw [Rat.min_def]; split <;> grind
  have z := reversePeer (size g) (sum Pair.d g) (sum Pair.d ys) (min 1 (mass ys))
    (totals g).1 (by grind) (by grind) r.1 r.2.1 r.2.2
  have v := times z (square (rise x))
  unfold budget infoAt term
  rw [F,M]
  unfold sq at v ⊢
  grind

theorem forwardRow (g : Group) (x : Pair) (hx : x ∈ g) :
    1 * sq (term g x) ≤ budget g * infoAt g x := by
  have v := times (rowBounds g x hx).2.2.2 (square (rise x))
  unfold term infoAt
  unfold sq at v ⊢
  grind

theorem totalUpper (g : Group) : sq (gap g) ≤ denom g * full g := by
  have a := squares (totals g).2.2.2.2.2 (sandwich g).1
  have b := cauchy (term g) g
  have c := times (addBounds (fun x => sq (term g x)) (infoAt g) 1 (budget g)
    g (forwardRow g)) (totals g).1
  unfold denom full
  grind

theorem totalLower (g : Group) :
    budget g * full g ≤ 2*(size g + 4) * sq (gap g) := by
  have a := addBounds (infoAt g) (fun x => sq (term g x)) (budget g)
    (size g+4) g (reverseRow g)
  have b := addBounds (fun x => sq (term g x)) (term g) 1 (gap g) g (by
    intro x hx
    obtain ⟨i,j,_⟩ := rowBounds g x hx
    have k := times j i
    unfold sq
    grind)
  have c := times (sandwich g).2 (totals g).2.2.2.2.2
  have d : sum (fun x => sq (term g x)) g ≤ 2*sq (gap g) := by unfold sq at *; grind
  have s := (totals g).1
  have e := times d (show 0 ≤ size g+4 by grind)
  unfold full
  grind

def loss (m : Rat) := 2*m*(m+4)

theorem perGroup (g : Group) :
    0 ≤ folded g ∧ folded g ≤ full g ∧ full g ≤ loss (size g) * folded g := by
  have hs : 0 < size g ∨ g = [] := by
    cases g with
    | nil => exact Or.inr rfl
    | cons x xs =>
      have s := (totals xs).1
      simp only [size,sum] at *
      grind
  rcases hs with hs|rfl
  · have hb : 0 < budget g := by
      have := square (sum Pair.d g)
      unfold budget
      grind
    have hd : 0 < denom g := Rat.mul_pos hs hb
    have hdiv : folded g * denom g = sq (gap g) := Rat.div_mul_cancel (by grind)
    refine ⟨?_,?_,?_⟩
    · apply Rat.le_of_mul_le_mul_right _ hd
      have := square (gap g)
      grind
    · apply Rat.le_of_mul_le_mul_right _ hd
      have := totalUpper g
      grind
    · apply Rat.le_of_mul_le_mul_right _ hb
      unfold denom at hdiv
      have v := totalLower g
      rw [← hdiv] at v
      unfold loss
      grind
  · decide +kernel

theorem panel (gs : List Group) (M : Rat) (h : ∀ g ∈ gs, size g ≤ M) :
    sum folded gs ≤ sum full gs ∧ sum full gs ≤ loss M * sum folded gs := by
  have u := addBounds folded full 1 1 gs (by
    intro g _
    have := (perGroup g).2.1
    grind)
  have v := addBounds full folded 1 (loss M) gs (by
    intro g hg
    obtain ⟨p,_,q⟩ := perGroup g
    have a := h g hg
    have b := (totals g).1
    have c := squares b a
    have e : loss (size g) ≤ loss M := by unfold sq at c; unfold loss; grind
    have := times e p
    grind)
  grind

def endpoint : Pair := ⟨1,0,by decide,by decide,by decide⟩

theorem attained :
    full [endpoint,endpoint] = 2 ∧ folded [endpoint,endpoint] = 1/12 ∧
    full [endpoint,endpoint] = loss 2 * folded [endpoint,endpoint] := by decide +kernel

-- Cross-multiplied ratio for common parameters after cancelling the
-- squared target gap. The two polynomial inequalities avoid division.
theorem common (m d e : Rat) (hm : 2 ≤ m) (he : 0 ≤ e) (hd : e ≤ d) :
    (1+m*sq d) * min 1 ((m-1)*sq d) ≤ (2*m-1)*sq (d+e) ∧
    4*m*(2*m-1) ≤ 24*sq (m-1) := by
  have u := times (squares (show 0 ≤ d by grind) (show d ≤ d+e by grind))
    (show 0 ≤ 2*m-1 by grind)
  have v := square (m-2)
  have p := Rat.mul_nonneg (show 0 ≤ m by grind) (square d)
  constructor
  · rw [Rat.min_def]
    split
    · grind
    · next h =>
      have w := times (show (m-1)*sq d ≤ 1 by grind) p
      grind
  · unfold sq at v ⊢
    grind

#print axioms perGroup
#print axioms panel
#print axioms attained
#print axioms common
end CountInfo
