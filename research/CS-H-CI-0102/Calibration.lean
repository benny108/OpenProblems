import Init
namespace Calibration

def hit (t s : Rat) : Rat := if t ≤ s ∨ t ≤ -s then 1 else 0
def orbit (x y z : Rat) := ((1+x)*(1+y)*(1+z)+(1-x)*(1-y)*(1-z))/8

def tail (a b c t x y z : Rat) :=
  orbit x y z * hit t (a+b+c) + orbit x y (-z) * hit t (a+b-c) +
  orbit x (-y) z * hit t (a-b+c) + orbit x (-y) (-z) * hit t (a-b-c)

def box (x u : Rat) := -u ≤ x ∧ x ≤ u ∧ u ≤ 1
def ordered (u x : Rat) := 0 ≤ u ∧ u ≤ x ∧ x ≤ 1

def upper (a b c : Rat) := ∀ t x y z u v w : Rat,
  box x u → box y v → box z w → tail a b c t x y z ≤ tail a b c t u v w
def lower (a b c : Rat) := ∀ t x y z u v w : Rat,
  ordered u x → ordered v y → ordered w z →
  tail a b c t u v w ≤ tail a b c t x y z ∧
  tail a b c t u v w ≤ tail a b c t (-x) (-y) (-z)

theorem prodBox (x y u v : Rat) (hx : box x u) (hy : box y v) : x*y ≤ u*v := by
  unfold box at *
  have := Rat.mul_nonneg (show 0 ≤ u-x by grind) (show 0 ≤ v+y by grind)
  have := Rat.mul_nonneg (show 0 ≤ u+x by grind) (show 0 ≤ v-y by grind)
  grind

theorem shape (a c t x y z : Rat) (ha : c ≤ a) (hc : 0 < c) :
    tail a a c t x y z =
    if t ≤ c then 1 else if t ≤ a+a-c then (1+x*y)/2
    else if t ≤ a+a+c then (1+x*y+x*z+y*z)/4 else 0 := by
  unfold tail orbit hit
  grind

theorem compare (a c t x y z u v w : Rat) (ha : c ≤ a) (hc : 0 < c)
    (h : x*y ≤ u*v) (i : x*z ≤ u*w) (j : y*z ≤ v*w) :
    tail a a c t x y z ≤ tail a a c t u v w := by
  rw [shape a c t x y z ha hc,shape a c t u v w ha hc]
  grind

theorem classify (a b c : Rat) (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c) :
    (upper a b c ∧ lower a b c) ↔ a = b := by
  constructor
  · intro h
    by_cases ne : a = b
    · exact ne
    have bad := h.1 (a-b+c) 0 1 (-1) 0 1 1 (by unfold box; grind)
      (by unfold box; grind) (by unfold box; grind)
    unfold tail orbit hit at bad
    grind
  · intro eq
    subst b
    constructor
    · intro t x y z u v w h i j
      exact compare a c t x y z u v w hb hc (prodBox x y u v h i)
        (prodBox x z u w h j) (prodBox y z v w i j)
    · intro t x y z u v w h i j
      unfold ordered at *
      have l : box u x := by unfold box; grind
      have m : box v y := by unfold box; grind
      have n : box w z := by unfold box; grind
      have r := prodBox u v x y l m
      have s := prodBox u w x z l n
      have q := prodBox v w y z m n
      exact ⟨compare a c t u v w x y z hb hc r s q,
        compare a c t u v w (-x) (-y) (-z) hb hc (by grind) (by grind) (by grind)⟩

theorem separate (a b c : Rat) (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c) :
    (upper a b c ↔ a = b) ∧ (lower a b c ↔ a = b) := by
  have both := (classify a b c ha hb hc).mpr
  refine ⟨⟨?_, fun e => (both e).1⟩, ⟨?_, fun e => (both e).2⟩⟩
  · intro h
    by_cases ne : a = b
    · exact ne
    have bad := h (a-b+c) 0 1 (-1) 0 1 1 (by unfold box; grind)
      (by unfold box; grind) (by unfold box; grind)
    unfold tail orbit hit at bad
    grind
  · intro h
    by_cases ne : a = b
    · exact ne
    have bad := (h (a-b+c) (1/2) 1 1 (1/2) 1 (1/2)
      (by unfold ordered; grind) (by unfold ordered; grind) (by unfold ordered; grind)).1
    unfold tail orbit hit at bad
    grind

#print axioms classify
#print axioms separate
end Calibration
