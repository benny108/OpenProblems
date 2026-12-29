import Quadratic

/- A prior on the directions is used only for the proof. The final theorem
   supplies a single vector of directions against any randomized sign test. -/
namespace Small
open Quadratic

def eo : Block → Rat × Rat
  | [] => (1,0)
  | x::xs => ((eo xs).1 + mass x*(eo xs).2, (eo xs).2 + mass x*(eo xs).1)

abbrev even (g : Block) := (eo g).1
abbrev odd (g : Block) := (eo g).2

theorem pieces (g : Block) : 1 ≤ even g ∧ 0 ≤ odd g ∧ odd g ≤ S g*even g ∧
    (1-edges mass g)*even g ≤ 1 := by
  induction g with
  | nil => simp only [even,odd,eo,S,total,edges]; grind
  | cons x xs ih =>
    have hx := (base x).1
    have p := pos xs
    have a := Rat.mul_nonneg hx ih.2.1
    have b := Rat.mul_nonneg hx (show 0 ≤ even xs by grind)
    have c := Rat.mul_le_mul_of_nonneg_left ih.2.2.1 hx
    have d := Rat.mul_nonneg (show 0 ≤ mass x+S xs by grind) a
    have e := Rat.mul_nonneg (Rat.mul_nonneg hx p.1) a
    have f := Rat.mul_nonneg p.2.2.2 a
    rw [show S (x::xs) = mass x + S xs from rfl,edges]
    change 1 ≤ even xs + mass x*odd xs ∧ 0 ≤ odd xs + mass x*even xs ∧
      odd xs + mass x*even xs ≤ _*(even xs + mass x*odd xs) ∧
      (1-(mass x*S xs+edges mass xs))*(even xs + mass x*odd xs) ≤ 1
    grind

def cost : Panel → Rat
  | [] => 1
  | g::gs => even g * cost gs

theorem smallCost (gs : Panel) : 1 ≤ cost gs ∧ (1-I gs)*cost gs ≤ 1 := by
  induction gs with
  | nil => simp only [cost,I,total]; grind
  | cons g gs ih =>
    have a := pieces g
    have p := totalBound gs
    have b := Rat.mul_nonneg (show 0 ≤ even g-1 by grind) (show 0 ≤ cost gs by grind)
    have c := Rat.mul_le_mul_of_nonneg_right a.2.2.2 (show 0 ≤ cost gs by grind)
    have d := Rat.mul_nonneg p.1 b
    rw [cost,show I (g::gs) = edges mass g + I gs from rfl]
    grind

abbrev Test := List Bool → Rat
def signs : Block → Rat → Test → Rat
  | [], _, f => f []
  | x::xs,s,f => ((1+s*x.d)*signs xs s (fun z => f (true::z)) +
                    (1-s*x.d)*signs xs s (fun z => f (false::z)))/2

def mix (g : Block) (a b : Rat) (f : Test) :=
  ((a+b)*signs g 1 f + (a-b)*signs g (-1) f)/2

def envelope (f h : Test) (c : Rat) :=
  ∀ z a, 0 ≤ a → a*f z ≤ h z + (a^2*c-a)/2 + 1/8

theorem transfer (g : Block) (a b : Rat) (f h : Test) (c : Rat)
    (k : envelope f h c) (l : -a ≤ b) (u : b ≤ a) :
    mix g a b f ≤ signs g 0 h + ((a^2*even g + b^2*odd g)*c-a)/2 + 1/8 := by
  induction g generalizing a b f h with
  | nil =>
    have t := k [] a (by grind)
    simp only [mix,signs,even,odd,eo]
    grind
  | cons x xs ih =>
    have one := x.hi
    have zero := x.lo
    have pp := Rat.mul_nonneg (show 0 ≤ a+b by grind) (show 0 ≤ 1+x.d by grind)
    have pm := Rat.mul_nonneg (show 0 ≤ a+b by grind) (show 0 ≤ 1-x.d by grind)
    have mp := Rat.mul_nonneg (show 0 ≤ a-b by grind) (show 0 ≤ 1+x.d by grind)
    have mm := Rat.mul_nonneg (show 0 ≤ a-b by grind) (show 0 ≤ 1-x.d by grind)
    have t := ih (a+x.d*b) (b+x.d*a) (fun z => f (true::z)) (fun z => h (true::z))
      (fun z => k (true::z)) (by grind) (by grind)
    have v := ih (a-x.d*b) (b-x.d*a) (fun z => f (false::z)) (fun z => h (false::z))
      (fun z => k (false::z)) (by grind) (by grind)
    unfold mix at t v ⊢
    simp only [signs, even, odd,eo,mass] at t v ⊢
    grind

def av : Panel → Test → Rat
  | [], f => f []
  | g::gs, f => av gs (fun z => mix g 1 0 (fun w => f (w++z)))

def fair : Panel → Test → Rat
  | [], f => f []
  | g::gs, f => fair gs (fun z => signs g 0 (fun w => f (w++z)))

theorem propagate (gs : Panel) (f h : Test) (c : Rat) (k : envelope f h c) :
    ∀ a : Rat, 0 ≤ a → a*av gs f ≤ fair gs h + (a^2*cost gs*c-a)/2 + 1/8 := by
  induction gs generalizing c f h with
  | nil =>
    intro a ha
    have := k [] a ha
    simp only [av,fair,cost]
    grind
  | cons g gs ih =>
    have z : envelope (fun z => mix g 1 0 (fun w => f (w++z)))
        (fun z => signs g 0 (fun w => h (w++z))) (even g*c) := by
      intro z a ha
      have := transfer g a 0 (fun w => f (w++z)) (fun w => h (w++z)) c
        (fun w => k (w++z)) (by grind) ha
      unfold mix at this ⊢
      grind
    intro a ha
    have := ih _ _ _ z a ha
    rw [av,fair,cost]
    grind

theorem contrast (gs : Panel) (f : Test) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (h : I gs ≤ 1/5) : av gs f ≤ fair gs f + 1/4 := by
  have k : envelope f f 1 := by
    intro z a _
    have s := hf z
    have w := square (a-1/2)
    have v := square (a-3/2)
    by_cases ha : a ≤ 1
    · have := Rat.mul_nonneg (show 0 ≤ 1-a by grind) s.1
      grind
    · have := Rat.mul_nonneg (show 0 ≤ a-1 by grind) (show 0 ≤ 1-f z by grind)
      grind
  have p := propagate gs f f 1 k 1 (by grind)
  have c := smallCost gs
  have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ cost gs by grind)
  grind

def dir (s : Bool) : Rat := if s then 1 else -1
def oriented : Panel → List Bool → Test → Rat
  | [], _, f => f []
  | _::_, [], _ => 0
  | g::gs,s::ss,f => oriented gs ss (fun z => signs g (dir s) (fun w => f (w++z)))

theorem signsLin (g : Block) (s : Rat) (f h : Test) :
    signs g s (fun z => (f z+h z)/2) = (signs g s f + signs g s h)/2 := by
  induction g generalizing f h with
  | nil => rfl
  | cons x xs ih => simp only [signs,ih]; grind

theorem orientedLin (gs : Panel) (ds : List Bool) (f h : Test) :
    oriented gs ds (fun z => (f z+h z)/2) = (oriented gs ds f + oriented gs ds h)/2 := by
  induction gs generalizing ds f h with
  | nil => rfl
  | cons g gs ih =>
    cases ds with
    | nil => simp only [oriented]; grind
    | cons s ss => simp only [oriented,signsLin,ih]

theorem witness (gs : Panel) (f : Test) :
    ∃ ds, ds.length = gs.length ∧ oriented gs ds f ≤ av gs f := by
  induction gs generalizing f with
  | nil => exact ⟨[],rfl,by simp [oriented,av]⟩
  | cons g gs ih =>
    let p : Test := fun z => signs g 1 (fun w => f (w++z))
    let m : Test := fun z => signs g (-1) (fun w => f (w++z))
    have eq : av (g::gs) f = av gs (fun z => (p z+m z)/2) := by
      rw [av]
      apply congrArg (av gs)
      funext z
      unfold p m mix
      grind
    obtain ⟨ss,hs,hi⟩ := ih (fun z => (p z+m z)/2)
    rw [orientedLin] at hi
    rw [eq]
    by_cases z : oriented gs ss p ≤ oriented gs ss m
    · refine ⟨true::ss,by simp [hs],?_⟩
      change oriented gs ss p ≤ _
      grind
    · refine ⟨false::ss,by simp [hs],?_⟩
      change oriented gs ss m ≤ _
      grind

theorem lowerBound (gs : Panel) (f : Test) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (h : I gs ≤ 1/5) :
    ∃ ds, ds.length = gs.length ∧ 3/4 ≤ fair gs f + (1-oriented gs ds f) := by
  obtain ⟨ds,hd,hw⟩ := witness gs f
  have k := contrast gs f hf h
  exact ⟨ds,hd,by grind⟩

#print axioms lowerBound
end Small
