import Init
namespace Geometry

/- Distances have already been multiplied by the Lipschitz constant.
   The two ordered inequalities express an absolute difference. -/
variable {n : Nat}
abbrev Costs (n : Nat) := Fin n → Bool → Fin n → Bool → Rat
def orient (x : Bool) (a : Rat) := if x then a else -a
def p (x : Bool) (a : Rat) := (1 + orient x a)/2
def feasible (D : Costs n) (t : Fin n → Rat) :=
  ∀ i x j y, p x (t i) - p y (t j) ≤ D i x j y

def aligned (g : Fin n → Nat) (a : Fin n → Rat) (s : Nat → Bool) :=
  fun i => orient (s (g i)) (a i)

theorem directions (D : Costs n) (a : Fin n → Rat) (g : Fin n → Nat)
    (ha : ∀ i, 0 ≤ a i) :
    (∀ s, feasible D (aligned g a s)) ↔
      ∀ i x j y, if g i = g j then
        orient x (a i) - orient y (a j) ≤ 2*D i x j y ∧
        orient y (a j) - orient x (a i) ≤ 2*D i x j y
      else a i + a j ≤ 2*D i x j y := by
  constructor
  · intro h i x j y
    split
    · have u := h (fun _ => true) i x j y
      have v := h (fun _ => false) i x j y
      unfold aligned p orient at *
      grind
    · have u := h (fun k => if k = g i then x else !y) i x j y
      unfold aligned p orient at *
      cases x <;> cases y <;> grind
  · intro h s i x j y
    have k := h i x j y
    have := ha i
    have := ha j
    unfold aligned p orient at *
    grind

theorem box (D : Costs n) (a : Fin n → Rat) (ha : ∀ i, 0 ≤ a i)
    (diag : ∀ i x, 0 ≤ D i x i x)
    (edge : ∀ i x, a i ≤ D i x i (!x)) :
    (∀ t, (∀ i, -a i ≤ t i ∧ t i ≤ a i) → feasible D t) ↔
    ∀ i x j y, i ≠ j → a i + a j ≤ 2*D i x j y := by
  constructor
  · intro h i x j y ne
    let t := fun k => if k = i then orient x (a k) else orient (!y) (a k)
    have ok : ∀ k, -a k ≤ t k ∧ t k ≤ a k := by
      intro k
      have := ha k
      unfold t orient
      grind
    have z := h t ok i x j y
    unfold t p orient at z
    cases x <;> cases y <;> grind
  · intro h t ht i x j y
    have := ht i
    have := ht j
    unfold p orient
    by_cases e : i = j
    · subst j
      have := diag i x
      have := edge i x
      cases x <;> cases y <;> grind
    · have := h i x j y e
      grind

#print axioms directions
#print axioms box

/- A test lists rejection probabilities on (++), (+-), (-+), (--). -/
structure Rule where
  pp : Rat
  pm : Rat
  mp : Rat
  mm : Rat
  ok : 0 ≤ pp ∧ pp ≤ 1 ∧ 0 ≤ pm ∧ pm ≤ 1 ∧
       0 ≤ mp ∧ mp ≤ 1 ∧ 0 ≤ mm ∧ mm ≤ 1

def power (f : Rule) (x y : Rat) :=
  ((1+x)*(1+y)*f.pp+(1+x)*(1-y)*f.pm+
   (1-x)*(1+y)*f.mp+(1-x)*(1-y)*f.mm)/4

def agree : Rule := ⟨1,0,0,1,by grind⟩

theorem prod (x y u : Rat) (l : -2*u ≤ x+y) (r : x+y ≤ 2*u) :
    x*y ≤ u*u := by
  have := Rat.mul_nonneg (show 0 ≤ 2*u+x+y by grind) (show 0 ≤ 2*u-x-y by grind)
  by_cases h : x ≤ y
  · have := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y-x by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ x-y by grind) (show 0 ≤ x-y by grind)
    grind

theorem rectUpper (x y v w u d : Rat) (hd : 0 ≤ d)
    (l : -2*u ≤ x+y) (r : x+y ≤ 2*u)
    (alt : (d ≤ v ∧ d ≤ w) ∨ (v ≤ -d ∧ w ≤ -d)) :
    power agree x y + (1-power agree v w) ≤ 1-(d*d-u*u)/2 := by
  have k := prod x y u l r
  have m : d*d ≤ v*w := by
    rcases alt with a | b
    · have := Rat.mul_le_mul_of_nonneg_left a.1 hd
      have := Rat.mul_le_mul_of_nonneg_left a.2 (show 0 ≤ v by grind)
      grind
    · have := Rat.mul_le_mul_of_nonneg_left (show d ≤ -v by grind) hd
      have := Rat.mul_le_mul_of_nonneg_left (show d ≤ -w by grind) (show 0 ≤ -v by grind)
      grind
  simp only [power,agree]
  grind

theorem rectLower (f : Rule) (u d a b : Rat) (hu : 0 ≤ u) (hd : u ≤ d)
    (l : power f u u ≤ a) (r : power f (-u) (-u) ≤ a)
    (s : 1-power f d d ≤ b) (t : 1-power f (-d) (-d) ≤ b) :
    1-(d*d-u*u)/2 ≤ a+b := by
  have k := f.ok
  have h := Rat.mul_nonneg (show 0 ≤ d-u by grind) (show 0 ≤ d+u by grind)
  have := Rat.mul_nonneg (show 0 ≤ d*d-u*u by grind)
    (show 0 ≤ 2-f.pp-f.mm+f.pm+f.mp by grind)
  unfold power at *
  grind

#print axioms rectUpper
#print axioms rectLower

section Extension
variable {X : Type} (dist : X → X → Rat) (f : X → Rat)

def extend (z : X) : List X → Rat
  | [] => 1
  | x::xs => min (f x + dist z x) (extend z xs)

theorem lip (xs : List X) (z w : X) (pos : ∀ x y, 0 ≤ dist x y)
    (tri : ∀ x y t, dist x t ≤ dist x y + dist y t) :
    extend dist f z xs ≤ extend dist f w xs + dist z w := by
  induction xs with
  | nil => simp only [extend]; have := pos z w; grind
  | cons x xs ih =>
    have := tri z w x
    simp only [extend]
    grind

theorem interpolation (xs : List X) (z : X) (hz : dist z z = 0)
    (ok : ∀ x ∈ xs, 0 ≤ f x ∧ f x ≤ 1)
    (valid : ∀ x ∈ xs, f z ≤ f x + dist z x)
    (pos : ∀ x, 0 ≤ dist z x) (bound : f z ≤ 1) :
    0 ≤ extend dist f z xs ∧ extend dist f z xs ≤ 1 ∧
    f z ≤ extend dist f z xs ∧ (z ∈ xs → extend dist f z xs = f z) := by
  induction xs with
  | nil => simp only [extend,List.not_mem_nil]; grind
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at ok valid
    have := ih ok.2 valid.2
    have := pos x
    rw [extend,List.mem_cons]
    grind

theorem rangeBound (xs : List X) (z : X) (ok : ∀ x ∈ xs, 0 ≤ f x)
    (pos : ∀ x, 0 ≤ dist z x) :
    0 ≤ extend dist f z xs ∧ extend dist f z xs ≤ 1 := by
  induction xs with
  | nil => simp only [extend]; grind
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at ok
    have := ih ok.2
    have := pos x
    rw [extend]
    grind

#print axioms rangeBound
#print axioms lip
#print axioms interpolation
end Extension
end Geometry
