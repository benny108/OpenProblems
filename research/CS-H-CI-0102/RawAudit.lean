import ThreeRisk

/-! Transfer the minimax result to all tests observing three assignments
    and the three labels, with unrestricted valid nuisance baselines.
    Each observation is (assignment sign, label sign), label sign = 2Y-1. -/
namespace Folded.ThreeRisk

abbrev Obs := Int × Int
abbrev FullTest := Obs → Obs → Obs → Rat

def sign (x : Int) := x = 1 ∨ x = -1
def validObs (o : Obs) := sign o.1 ∧ sign o.2
def validPair (p : Pair) := 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1
def fullLegal (f : FullTest) :=
  ∀ a b c, validObs a → validObs b → validObs c → 0 ≤ f a b c ∧ f a b c ≤ 1

def one (p : Pair) (f : Obs → Rat) :=
  (p.2*f (1,1) + (1-p.2)*f (1,-1) + p.1*f (-1,1) + (1-p.1)*f (-1,-1))/2
def fullEval (x y z : Pair) (f : FullTest) :=
  one x (fun a => one y (fun b => one z (f a b)))

def fullControls (fixed : Bool) (h u d b : Rat) (f : FullTest) (s t : Rat) :=
  fullLegal f ∧
  (∀ x y z, validPair x → validPair y → validPair z →
    cap (gap x) h → cap (gap y) u → cap (gap z) u → fullEval x y z f ≤ s) ∧
  (∀ x y z, validPair x → validPair y → validPair z →
    (positive fixed d b (gap x) (gap y) (gap z) ∨
     positive fixed d b (-(gap x)) (-(gap y)) (-(gap z))) → 1 - fullEval x y z f ≤ t)

def fullMinimax (fixed : Bool) (h u d b v : Rat) :=
  (∃ f s t, fullControls fixed h u d b f s t ∧ s+t = v) ∧
  ∀ f s t, fullControls fixed h u d b f s t → v ≤ s+t

def agree (o : Obs) := o.1 * o.2
def viaSigns (f : Test) : FullTest := fun a b c => f (agree a) (agree b) (agree c)

theorem signMul {x y} (a : sign x) (b : sign y) : sign (x*y) := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> unfold sign <;> grind

theorem oneSign (p : Pair) (f : Int → Rat) :
    one p (fun o => f (agree o)) = toss (gap p) f := by
  simp [one,agree,toss,gap]
  grind

theorem signLaw (x y z : Pair) (f : Test) :
    fullEval x y z (viaSigns f) = eval3 (gap x) (gap y) (gap z) f := by
  unfold fullEval viaSigns eval3
  simp only [oneSign]
  have second (a : Obs) := oneSign y (fun b => toss (gap z) (f (agree a) b))
  simp only [second]
  exact oneSign x (fun a => toss (gap y) (fun b => toss (gap z) (f a b)))

def decodeOne (z x : Int) : Obs := (x,x*z)
def average (f : FullTest) : Test := fun a b c =>
  toss 0 fun x => toss 0 fun y => toss 0 fun z =>
    f (decodeOne a x) (decodeOne b y) (decodeOne c z)

theorem oneCentered (t : Rat) (f : Obs → Rat) :
    one (centered t) f = toss t (fun a => toss 0 (fun x => f (decodeOne a x))) := by
  simp [one,centered,toss,decodeOne]
  grind

theorem commute (a b : Rat) (f : Int → Int → Rat) :
    toss a (fun x => toss b (f x)) = toss b (fun y => toss a (fun x => f x y)) := by
  unfold toss
  grind

theorem transpose (v w : Rat) (f : Int → Int → Int → Int → Int → Rat) :
    (toss 0 fun x => toss v fun b => toss 0 fun y => toss w fun c => toss 0 (f x b y c)) =
    (toss v fun b => toss w fun c => toss 0 fun x => toss 0 fun y => toss 0 (f x b y c)) := by
  rw [commute 0 v (fun x b => toss 0 fun y => toss w fun c => toss 0 (f x b y c))]
  congr 1
  funext b
  have eq (x : Int) := commute 0 w (fun y c => toss 0 (f x b y c))
  simp only [eq]
  exact commute 0 w (fun x c => toss 0 fun y => toss 0 (f x b y c))

theorem centeredLaw (a b c : Rat) (f : FullTest) :
    fullEval (centered a) (centered b) (centered c) f = eval3 a b c (average f) := by
  unfold fullEval eval3 average
  simp only [oneCentered]
  congr 1
  funext s
  exact transpose b c (fun x t y u z => f (decodeOne s x) (decodeOne t y) (decodeOne u z))

theorem fairBound (f : Int → Rat) (h : ∀ x, sign x → 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ toss 0 f ∧ toss 0 f ≤ 1 := by
  have a := h 1 (Or.inl rfl)
  have b := h (-1) (Or.inr rfl)
  unfold toss
  grind

theorem averageLegal {f} (h : fullLegal f) : legal (average f) := by
  intro a b c ha hb hc
  unfold average
  apply fairBound
  intro x hx
  apply fairBound
  intro y hy
  apply fairBound
  intro z hz
  exact h _ _ _ ⟨hx,signMul hx ha⟩ ⟨hy,signMul hy hb⟩ ⟨hz,signMul hz hc⟩

theorem pairCenter {a : Rat} (l : -1 ≤ a) (r : a ≤ 1) : validPair (centered a) := by
  simp only [validPair,centered]
  grind

theorem gapCenter (a : Rat) : gap (centered a) = a := by
  simp only [gap,centered]
  grind

theorem validCap {x a : Rat} (hx : cap x a) : validPair (centered x) := by
  unfold cap at hx
  exact pairCenter (by grind) (by grind)

variable {h u d b s t : Rat} {fixed : Bool}
theorem liftControl {f : Test} (e : controls fixed h u d b f s t) :
    fullControls fixed h u d b (viaSigns f) s t := by
  obtain ⟨ok,hs,ht⟩ := e
  refine ⟨?_,?_,?_⟩
  · intro x y z hx hy hz
    exact ok _ _ _ (signMul hx.1 hx.2) (signMul hy.1 hy.2) (signMul hz.1 hz.2)
  · intro x y z _ _ _ a c d'
    rw [signLaw]
    exact hs _ _ _ a c d'
  · intro x y z _ _ _ a
    rw [signLaw]
    exact ht _ _ _ a

theorem centeredControl {f : FullTest} (p : Admissible h u d b)
    (e : fullControls fixed h u d b f s t) : controls fixed h u d b (average f) s t := by
  obtain ⟨ok,hs,ht⟩ := e
  obtain ⟨hp,hu,ut,dp,dt,bp,bu⟩ := p
  refine ⟨averageLegal ok,?_,?_⟩
  · intro x y z hx hy hz
    rw [← centeredLaw]
    apply hs _ _ _ (validCap hx) (validCap hy) (validCap hz)
    all_goals rw [gapCenter]; assumption
  · intro x y z e
    rw [← centeredLaw]
    have bounds : (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) ∧ (-1 ≤ z ∧ z ≤ 1) := by
      unfold positive at e
      grind
    apply ht _ _ _ (pairCenter bounds.1.1 bounds.1.2)
      (pairCenter bounds.2.1.1 bounds.2.1.2) (pairCenter bounds.2.2.1 bounds.2.2.2)
    simp only [gapCenter]
    exact e

theorem transfer {v : Rat} (p : Admissible h u d b) (m : minimax fixed h u d b v) :
    fullMinimax fixed h u d b v := by
  obtain ⟨⟨f,s,t,e,eq⟩,lo⟩ := m
  exact ⟨⟨viaSigns f,s,t,liftControl e,eq⟩,fun g a b' h' => lo _ a b' (centeredControl p h')⟩

/-- The risk over the full data agrees with the risk over the signs. -/
theorem fullBoth (p : Admissible h u d b) :
    fullMinimax false h u d b
      (1-max (2*d*b-2*h*u+min (h/u) (2*d/(1+b))*(u^2-b^2)) 0/4) ∧
    fullMinimax true h u d b (1-max (2*d*b-2*h*u+h/u*(u^2-b^2)) 0/4) :=
  ⟨transfer p (both p).1, transfer p (both p).2⟩

#print axioms fullBoth
end Folded.ThreeRisk
