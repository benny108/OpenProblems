import Init

/-!
CS-H-CI-0086 (A28). Two independent samples linked by a text dictionary.
Bin Huang (@benny108), with OpenAI Codex assistance. See README.md for provenance.
-/
namespace Boundless.Curated.CS_H_CI_0086

def unit (x : Rat) := 0 ≤ x ∧ x ≤ 1
def gap (x y : Rat) := if x ≤ y then y-x else x-y
def mean {n : Nat} (f : Fin n → Rat) := ((List.finRange n).map f).sum / (n : Rat)
def arm (b : Bool) : Rat := if b then 1 else 0

/-- A public pair per context, with a latent text-to-treatment dictionary.
The coordinate maps describe what was actually rendered. -/
structure World (n : Nat) where
  text : Fin n → Bool → String
  label : String → Bool
  g : String → Rat
  h : String → Rat
  context : Fin n → Rat
  response : Fin n → Rat → Rat → Rat

def valid {n : Nat} (w : World n) (G H : Rat) : Prop :=
  (∀ i, w.label (w.text i false) ≠ w.label (w.text i true)) ∧
  (∀ i, unit (w.context i)) ∧
  (∀ i b, unit (w.g (w.text i b)) ∧ unit (w.h (w.text i b))) ∧
  (∀ i x y, unit x → unit y → unit (w.response i x y)) ∧
  (∀ i x y u v, unit x → unit y → unit u → unit v →
    gap (w.response i x y) (w.response i u v) ≤ gap x u + gap y v) ∧
  (∀ b, mean (fun i => gap (w.g (w.text i b)) (arm (w.label (w.text i b)))) ≤ G) ∧
  (∀ b, mean (fun i => gap (w.h (w.text i b)) (w.context i)) ≤ H)

def effect {n : Nat} (w : World n) :=
  mean fun i => w.response i 1 (w.context i) - w.response i 0 (w.context i)

structure Data (n : Nat) where
  text : Fin n → Bool → String
  training : Fin n → Option (Bool → Bool)
  outcomes : Fin n → Option (Bool → Rat)

abbrev Mask (n : Nat) := Fin n → Bool

def observe {n : Nat} (w : World n) (a b : Mask n) : Data n where
  text := w.text
  training i := if a i then some (fun j => w.label (w.text i j)) else none
  outcomes i := if b i then some (fun j =>
    let s := w.text i j
    w.response i (w.g s) (w.h s)) else none

def integrate {n : Nat} (p : Rat) (f : Mask n → Rat) :
    List (Fin n) → Mask n → Rat
  | [], a => f a
  | i::is, a =>
    p * integrate p f is (fun j => if j=i then true else a j) +
    (1-p) * integrate p f is (fun j => if j=i then false else a j)

def expect {n : Nat} (p : Rat) (f : Mask n → Rat) :=
  integrate p f (List.finRange n) (fun _ => false)

def risk {n : Nat} (p q : Rat) (e : Data n → Rat) (w : World n) :=
  expect p fun a => expect q fun b => (e (observe w a b) - effect w)^2

def rate (n : Nat) (p q G H : Rat) :=
  (G+H)^2 + (1-p*q)/(1+(n:Rat)*p*q)

/-- Uniform two-sided minimax MSE, including full coverage and no overlap. -/
def OpenProblem : Prop :=
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
  ∀ (n : Nat) (p q G H : Rat), 0 < n → unit p → unit q → unit G → unit H →
    (∃ e : Data n → Rat, ∀ w, valid w G H → risk p q e w ≤ C * rate n p q G H) ∧
    (∀ e : Data n → Rat, ∃ w, valid w G H ∧ c * rate n p q G H ≤ risk p q e w)

end Boundless.Curated.CS_H_CI_0086

namespace Boundless.Curated.CS_H_CI_0086
variable {n : Nat}

theorem constant (hn : 0<n) (x : Rat) : mean (fun _ : Fin n => x)=x := by
  have aux (l : List (Fin n)) : (l.map (fun _ => x)).sum = (l.length : Rat)*x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,ih]
      simp
      grind
  unfold mean
  rw [aux,List.length_finRange]
  have : (n:Rat)≠0 := by have := Rat.natCast_pos.mpr hn; grind
  grind

def alt (d : Rat) (background : Bool) (x y : Rat) :=
  if background then min x (max 0 (d-y)) else max 0 (x-(1-d))

def witness (n : Nat) (d : Rat) (background active : Bool) : World n where
  text _ b := if b then "B" else "A"
  label s := s == "B"
  g s := if s == "B" then (if background then 1 else 1-d) else 0
  h s := if s == "B" then (if background then d else 0) else 0
  context _ := 0
  response _ x y := if active then alt d background x y else 0

theorem indistinguishable (hn : 0<n) (d : Rat) (hd : unit d) (bg : Bool) :
    (∀ a b, observe (witness n d bg false) a b = observe (witness n d bg true) a b) ∧
    effect (witness n d bg false)=0 ∧ effect (witness n d bg true)=d := by
  unfold unit at hd
  have zero (b : Bool) :
      let w := witness n d bg true
      let s := w.text (⟨0,hn⟩) b
      alt d bg (w.g s) (w.h s)=0 := by
    cases b <;> cases bg <;> simp [witness,alt] <;> grind
  constructor
  · intro a b
    unfold observe
    congr 1
    funext i
    split
    · congr 1
      funext j
      exact (zero j).symm
    · rfl
  · unfold effect
    simp only [witness,ite_true,Bool.false_eq_true,ite_false,constant hn]
    cases bg <;> simp [alt] <;> grind
end Boundless.Curated.CS_H_CI_0086
#print axioms Boundless.Curated.CS_H_CI_0086.indistinguishable
namespace Boundless.Curated.CS_H_CI_0086

theorem feasible {n : Nat} (hn : 0<n) (G H d : Rat) (g : unit G) (h : unit H)
    (bg active : Bool) (ed : d = if bg then H else G) :
    valid (witness n d bg active) G H := by
  subst d
  unfold unit at g h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; simp [witness]
  · intro i; simp [witness,unit]; grind
  · intro i b; cases b <;> cases bg <;> simp [witness,unit] <;> grind
  · intro i x y hx hy
    unfold unit at *
    cases active <;> cases bg <;> simp [witness,alt] <;> grind
  · intro i x y u v hx hy hu hv
    cases active <;> cases bg <;> simp [witness,alt,gap] <;> grind
  · intro b
    cases b <;> cases bg <;> simp [witness,arm,constant hn,gap] <;> grind
  · intro b
    cases b <;> cases bg <;> simp [witness,constant hn,gap] <;> grind
end Boundless.Curated.CS_H_CI_0086
#print axioms Boundless.Curated.CS_H_CI_0086.feasible
namespace Boundless.Curated.CS_H_CI_0086
variable {n : Nat}
theorem averagePair (p : Rat) (hp : unit p) (f g : Mask n → Rat) (r : Rat)
    (h : ∀ a, r ≤ f a + g a) : r ≤ expect p f + expect p g := by
  have recBound (xs : List (Fin n)) (a : Mask n) :
      r ≤ integrate p f xs a + integrate p g xs a := by
    induction xs generalizing a with
    | nil => exact h a
    | cons i xs ih =>
      have mul (z : Rat) (hz : 0≤z) (u : Mask n) :
          z*r ≤ z*(integrate p f xs u + integrate p g xs u) := by
        have := Rat.mul_nonneg hz (show 0≤integrate p f xs u + integrate p g xs u-r by
          have := ih u; grind)
        grind
      have x := mul p hp.1 (fun j => if j=i then true else a j)
      have y := mul (1-p) (by have := hp.2; grind) (fun j => if j=i then false else a j)
      rw [integrate,integrate]
      grind
  exact recBound _ _

theorem biasFloor (hn : 0<n) (p q G H : Rat) (hp : unit p) (hq : unit q)
    (g : unit G) (h : unit H) (e : Data n → Rat) :
    ∃ w, valid w G H ∧ (G+H)^2 ≤ 16*risk p q e w := by
  let bg := decide (G≤H)
  let d := if bg then H else G
  have hd : unit d := by unfold d; split <;> assumption
  have sq (x : Rat) : 0≤x^2 := by
    by_cases t : 0≤x
    · have := Rat.mul_nonneg t t; grind
    · have a : 0≤ -x := by grind
      have := Rat.mul_nonneg a a; grind
  have big : (G+H)^2 ≤ 4*d^2 := by
    have t : G+H ≤ 2*d := by unfold d bg; simp; grind
    have := Rat.mul_nonneg (show 0≤2*d-(G+H) by grind)
      (show 0≤2*d+(G+H) by have := g.1; have := h.1; grind)
    grind
  obtain ⟨same,u,v⟩ := indistinguishable hn d hd bg
  have low : d^2/2 ≤ risk p q e (witness n d bg false) + risk p q e (witness n d bg true) := by
    apply averagePair p hp
    intro a
    apply averagePair q hq
    intro b
    rw [same,u,v]
    have := sq (2*e (observe (witness n d bg true) a b)-d)
    have := Rat.div_mul_cancel (a:=d^2) (show (2:Rat)≠0 by decide)
    grind
  have t := Rat.div_mul_cancel (a:=d^2) (show (2:Rat)≠0 by decide)
  by_cases z : (G+H)^2 ≤ 16*risk p q e (witness n d bg false)
  · exact ⟨_,feasible hn G H d g h bg false rfl,z⟩
  · exact ⟨_,feasible hn G H d g h bg true rfl,by grind⟩
end Boundless.Curated.CS_H_CI_0086
#print axioms Boundless.Curated.CS_H_CI_0086.biasFloor
