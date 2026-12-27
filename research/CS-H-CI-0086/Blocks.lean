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

namespace Boundless.Curated.CS_H_CI_0086
variable {n : Nat}
def sumOn (xs : List (Fin n)) (x : Fin n → Rat) := (xs.map x).sum
def ss (xs : List (Fin n)) (x : Fin n → Rat) := sumOn xs (fun i => (x i)^2)
def mask (a : Mask n) (x : Fin n → Rat) := fun i => if a i then x i else 0

theorem frozen (p : Rat) (F G : Mask n → Rat) (xs : List (Fin n)) (a : Mask n)
    (i : Fin n) (ni : i ∉ xs) (h : ∀ b, b i=a i → F b=G b) :
    integrate p F xs a = integrate p G xs a := by
  induction xs generalizing a with
  | nil => exact h a rfl
  | cons j xs ih =>
    simp at ni
    rw [integrate,integrate]
    have t (v : Bool) := ih (fun k => if k=j then v else a k) ni.2
      (by intro b e; apply h; simpa [ni.1] using e)
    rw [t true,t false]

theorem moments (p A B z : Rat) (xs : List (Fin n)) (x : Fin n → Rat)
    (a : Mask n) (nd : xs.Nodup) :
    integrate p (fun b => (A*sumOn xs (mask b x)-z)^2+B*ss xs (mask b x)) xs a =
      (A*p*sumOn xs x-z)^2+(A^2*p*(1-p)+B*p)*ss xs x := by
  induction xs generalizing a z with
  | nil => simp [integrate,sumOn,ss]
  | cons i xs ih =>
    obtain ⟨ni,d⟩ := List.nodup_cons.mp nd
    let u := fun v (j : Fin n) => if j=i then v else a j
    have step (v : Bool) :
        integrate p (fun b => (A*sumOn (i::xs) (mask b x)-z)^2+B*ss (i::xs) (mask b x))
          xs (u v) =
          (A*p*sumOn xs x-(z-A*(if v then x i else 0)))^2+
          (A^2*p*(1-p)+B*p)*ss xs x+B*(if v then x i else 0)^2 := by
      have shift (F : Mask n → Rat) (c : Rat) (l : List (Fin n)) (b : Mask n) :
          integrate p (fun m => F m+c) l b = integrate p F l b+c := by
        induction l generalizing b with
        | nil => rfl
        | cons j l recH => rw [integrate,integrate,recH,recH]; grind
      rw [← ih _ (u v) d,← shift]
      apply frozen _ _ _ _ _ i ni
      intro b e
      simp only [u,ite_true] at e
      simp only [sumOn,ss,mask,List.map_cons,List.sum_cons,e]
      grind
    rw [integrate,step true,step false]
    simp only [sumOn,ss,List.map_cons,List.sum_cons,ite_true,Bool.false_eq_true,ite_false]
    grind

abbrev allI (n : Nat) := List.finRange n
theorem overlap (p q A z : Rat) (x : Fin n → Rat) :
    (expect p fun a => expect q fun b =>
      (A*sumOn (allI n) (mask b (mask a x))-z)^2) =
    (A*(p*q)*sumOn (allI n) x-z)^2+A^2*(p*q)*(1-p*q)*ss (allI n) x := by
  have h (a : Mask n) := moments q A 0 z (allI n) (mask a x) (fun _ => false) (List.nodup_finRange n)
  simp only [allI,Rat.zero_mul,Rat.add_zero] at h
  unfold expect
  simp only [h]
  rw [moments _ _ _ _ _ _ _ (List.nodup_finRange n)]
  grind

def render (w : World n) (i : Fin n) (j : Bool) :=
  let s := w.text i j
  w.response i (w.g s) (w.h s)

def orient (b : Bool) (y : Bool → Rat) :=
  if b then y true - y false else y false - y true
def signed (w : World n) (i : Fin n) := orient (w.label (w.text i true)) (render w i)
def sample (d : Data n) (i : Fin n) :=
  match d.training i,d.outcomes i with
  | some t,some y => orient (t true) y
  | _,_ => 0
def estimate (A : Rat) (d : Data n) := A*sumOn (allI n) (sample d)

theorem identity (p q A : Rat) (w : World n) :
    risk p q (estimate A) w =
      (A*(p*q)*sumOn (allI n) (signed w)-effect w)^2+
      A^2*(p*q)*(1-p*q)*ss (allI n) (signed w) := by
  have h (a b : Mask n) : sample (observe w a b)=mask b (mask a (signed w)) := by
    funext i
    cases ha : a i <;> cases hb : b i <;> simp [sample,observe,mask,ha,hb,signed] <;> rfl
  unfold risk estimate
  simp only [h]
  exact overlap _ _ _ _ _

def target (w : World n) (i : Fin n) :=
  w.response i 1 (w.context i) - w.response i 0 (w.context i)
def eg (w : World n) (b : Bool) (i : Fin n) :=
  gap (w.g (w.text i b)) (arm (w.label (w.text i b)))
def eh (w : World n) (b : Bool) (i : Fin n) :=
  gap (w.h (w.text i b)) (w.context i)

theorem point {w : World n} {G H : Rat} (hw : valid w G H) (i : Fin n) :
    gap (signed w i) (target w i) ≤ eg w false i + eg w true i + eh w false i + eh w true i ∧
    -1 ≤ target w i ∧ target w i ≤ 1 ∧ (signed w i)^2 ≤ 1 := by
  obtain ⟨labels,ctx,coords,rng,lip,_,_⟩ := hw
  have r (b : Bool) : unit (render w i b) := rng i _ _ (coords i b).1 (coords i b).2
  have t (b : Bool) : unit (arm b) := by cases b <;> unfold arm unit <;> grind
  have bound (b : Bool) :
      gap (render w i b) (w.response i (arm (w.label (w.text i b))) (w.context i)) ≤
        eg w b i + eh w b i :=
    lip i _ _ _ _ (coords i b).1 (coords i b).2 (t _) (ctx i)
  have a := bound true
  have b := bound false
  have h := labels i
  have y : unit (w.response i 1 (w.context i)) := rng i _ _ (t true) (ctx i)
  have z : unit (w.response i 0 (w.context i)) := rng i _ _ (t false) (ctx i)
  have f := r false
  have g := r true
  unfold unit at y z f g
  have sq (x : Rat) (l : -1≤x) (u : x≤1) : x^2≤1 := by
    have := Rat.mul_nonneg (show 0≤1-x by grind) (show 0≤1+x by grind)
    grind
  refine ⟨?_,by unfold target; grind,by unfold target; grind,sq _ ?_ ?_⟩
  · unfold signed orient target gap
    unfold arm gap at a b
    grind
  · unfold signed orient; grind
  · unfold signed orient; grind

theorem aggregate {w : World n} {G H : Rat} (hw : valid w G H) (l : List (Fin n)) :
    gap (sumOn l (signed w)) (sumOn l (target w)) ≤
      sumOn l (eg w false)+sumOn l (eg w true)+sumOn l (eh w false)+sumOn l (eh w true) ∧
    -(l.length:Rat) ≤ sumOn l (target w) ∧ sumOn l (target w) ≤ l.length ∧
    ss l (signed w) ≤ l.length := by
  induction l with
  | nil => simp [sumOn,ss,gap]; grind
  | cons i l ih =>
    have := point hw i
    simp only [ss,sumOn,List.map_cons,List.sum_cons,List.length_cons,gap] at *
    simp only [Rat.natCast_add] at *
    grind

theorem times {x y a : Rat} (ha : 0≤a) (h : x≤y) : a*x≤a*y := by
  have := Rat.mul_nonneg ha (show 0≤y-x by grind)
  grind
theorem cancelPos {x y a : Rat} (ha : 0<a) (h : a*x≤a*y) : x≤y := by
  by_cases q : y<x
  · have := Rat.mul_lt_mul_of_pos_left q ha; grind
  · grind

theorem geometry (hn : 0<(n:Rat)) {w : World n} {G H : Rat} (hw : valid w G H) :
    gap (mean (signed w)) (effect w) ≤ 2*(G+H) ∧
    -1≤effect w ∧ effect w≤1 ∧ ss (allI n) (signed w) ≤ n := by
  have h := aggregate hw (allI n)
  have e (x : Fin n → Rat) : (n:Rat)*mean x=sumOn (allI n) x := by
    have := Rat.div_mul_cancel (a:=sumOn (allI n) x) (show (n:Rat)≠0 by grind)
    change (n:Rat)*(sumOn (allI n) x/n)=_
    grind
  have gb (b : Bool) : sumOn (allI n) (eg w b) ≤ n*G := by
    rw [← e]
    exact times (by grind) (hw.2.2.2.2.2.1 b)
  have hb (b : Bool) : sumOn (allI n) (eh w b) ≤ n*H := by
    rw [← e]
    exact times (by grind) (hw.2.2.2.2.2.2 b)
  rw [show (allI n).length=n from List.length_finRange] at h
  have f : (n:Rat)*effect w=sumOn (allI n) (target w) := e _
  have a := gb true
  have b := gb false
  have c := hb true
  have d := hb false
  have m := e (signed w)
  have bound : gap (sumOn (allI n) (signed w)) (sumOn (allI n) (target w)) ≤
      (n:Rat)*(2*(G+H)) := by
    apply Rat.le_trans h.1
    grind
  refine ⟨cancelPos hn ?_,cancelPos hn ?_,cancelPos hn ?_,h.2.2.2⟩
  · unfold gap at bound ⊢
    have mulSub (x y : Rat) : (n:Rat)*(x-y)=n*x-n*y := by grind
    split <;> rw [mulSub,m,f] <;> grind
  · rw [f]; grind
  · rw [f]; grind

theorem squareBound (x D : Rat) (l : -D≤x) (u : x≤D) : x^2≤D^2 := by
  have := Rat.mul_nonneg (show 0≤D-x by grind) (show 0≤D+x by grind)
  grind

def weight (N s : Rat) := if 1≤2*N*s then 1/(N*s) else 0

theorem varianceBound (N s Q : Rat) (_hn : 0<N) (hs : unit s) (hq : Q≤N)
    (big : 1≤2*N*s) :
    (1/(N*s))^2*s*(1-s)*Q ≤ 3*((1-s)/(1+N*s)) := by
  have t : 0<N*s := by grind
  have z := Rat.div_mul_cancel (a:=1) (show N*s≠0 by grind)
  have d := Rat.div_mul_cancel (a:=1-s) (show 1+N*s≠0 by grind)
  have r := times (show 0≤1-s by have := hs.2; grind) big
  have j := times (Rat.mul_nonneg hs.1 (show 0≤1-s by have := hs.2; grind)) hq
  have u := times (show 0≤1+N*s by grind) j
  have v := times (show 0≤N*s by grind) r
  apply cancelPos (Rat.mul_pos (Rat.mul_pos t t) (show 0<1+N*s by grind))
  have aux (A R : Rat) (az : A*(N*s)=1) (dr : R*(1+N*s)=1-s) :
      N*s*(N*s)*(1+N*s)*(A^2*s*(1-s)*Q) ≤ N*s*(N*s)*(1+N*s)*(3*R) := by
    rw [show N*s*(N*s)*(1+N*s)*(A^2*s*(1-s)*Q)=(1+N*s)*(s*(1-s)*Q) by grind,
      show N*s*(N*s)*(1+N*s)*(3*R)=3*(N*s)*(N*s)*(1-s) by grind]
    grind
  exact aux _ _ z d

theorem numeric (N s D x y Q : Rat) (hn : 0<N) (one : 1≤N) (hs : unit s)
    (bias : gap (x/N) y ≤ 2*D) (lo : -1≤y) (hi : y≤1) (hq : Q≤N) :
    (weight N s*s*x-y)^2+(weight N s)^2*s*(1-s)*Q ≤ 4*(D^2+(1-s)/(1+N*s)) := by
  have ns := Rat.mul_nonneg (show 0≤N by grind) hs.1
  have den : 0<1+N*s := by grind
  have d := Rat.div_mul_cancel (a:=1-s) (show 1+N*s≠0 by grind)
  have r : 0≤(1-s)/(1+N*s) := by
    apply cancelPos den
    have := hs.2
    grind
  unfold weight
  split
  next big =>
    have a := varianceBound N s Q hn hs hq big
    have eq : 1/(N*s)*s*x=x/N := by
      have z : N*s≠0 := by grind
      have nz : N≠0 := by grind
      grind
    rw [eq]
    unfold gap at bias
    have b := squareBound (x/N-y) (2*D) (by grind) (by grind)
    grind
  next small =>
    have t := times hs.1 one
    have h : 1≤3*((1-s)/(1+N*s)) := by
      apply cancelPos den
      grind
    have a := squareBound y 1 lo hi
    have b : 0≤D^2 := by
      by_cases q : 0≤D
      · have := Rat.mul_nonneg q q; grind
      · have z : 0≤ -D := by grind
        have := Rat.mul_nonneg z z; grind
    grind

theorem dictionaryUpper (hn : 0<n) (p q G H : Rat) (hp : unit p) (hq : unit q) :
    ∃ e : Data n → Rat, ∀ w, valid w G H → risk p q e w ≤ 4 * rate n p q G H := by
  refine ⟨estimate (weight n (p*q)),?_⟩
  intro w hw
  have hn' : 0<(n:Rat) := Rat.natCast_pos.mpr hn
  have one : 1≤(n:Rat) := by
    simpa using Rat.natCast_le_natCast.mpr (show 1≤n by omega)
  have s : unit (p*q) := by
    have := times hp.1 hq.2
    exact ⟨Rat.mul_nonneg hp.1 hq.1,by have := hp.2; grind⟩
  obtain ⟨a,b,c,d⟩ := geometry hn' hw
  rw [identity]
  unfold rate
  rw [show (n:Rat)*p*q=n*(p*q) by grind]
  exact numeric n (p*q) (G+H) (sumOn (allI n) (signed w)) (effect w)
    (ss (allI n) (signed w)) hn' one s a b c d
end Boundless.Curated.CS_H_CI_0086
#print axioms Boundless.Curated.CS_H_CI_0086.overlap
#print axioms Boundless.Curated.CS_H_CI_0086.dictionaryUpper

namespace Boundless.Curated.CS_H_CI_0086.Prior
variable {n k : Nat}
def token (i : Fin n) (b : Bool) :=
  String.ofList ((if b then 'b' else 'a') :: List.replicate i.val 'x')

def label (u : Mask n) (s : String) :=
  let j := s.length-1
  if h : j<n then (s.toList.head? == some 'b') ^^ u ⟨j,h⟩ else false

theorem readLabel (u : Mask n) (i : Fin n) (b : Bool) :
    label u (token i b) = (b ^^ u i) := by
  have len : (token i b).length-1=i.val := by
    unfold token
    rw [String.length_ofList,List.length_cons,List.length_replicate]
    omega
  unfold label
  simp only [len,dite_eq_left i.isLt]
  cases b <;> simp [token]

def sign (b : Bool) : Rat := if b then 1 else -1
def model (u v : Mask n) : World n where
  text := token
  label := label u
  g s := arm (label u s)
  h _ := 0
  context _ := 0
  response i x _ := if v i then x else 1-x

theorem legal (hn : 0<n) (u v : Mask n) {G H : Rat} (g : unit G) (h : unit H) :
    valid (model u v) G H := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; simp [model,readLabel]
  · intro i; simp [model,unit]; grind
  · intro i b; simp [model,unit,arm]; grind
  · intro i x y hx hy; unfold unit at *; simp [model]; grind
  · intro i x y a b hx hy ha hb; simp [model,gap]; grind
  · intro b
    have z (x : Rat) : gap x x=0 := by unfold gap; grind
    simp only [model,z,constant hn]
    exact g.1
  · intro b
    have z : gap 0 0=0 := by unfold gap; grind
    simp only [model,z,constant hn]
    exact h.1

theorem contrast (u v : Mask n) : effect (model u v) = mean (fun i => sign (v i)) := by
  apply congrArg mean
  funext i
  simp only [model,sign]
  grind

def flip (u s : Mask n) : Mask n := fun i => u i ^^ s i
def adjust (b s : Mask n) : Mask n := fun i => b i && s i

theorem invisible (a b u v s : Mask n) (miss : ∀ i, a i → b i → s i = false) :
    observe (model (flip u (adjust b s)) (flip v s)) a b = observe (model u v) a b := by
  unfold observe
  congr 1
  · funext i
    split
    · congr 1
      funext j
      simp only [model,readLabel,flip,adjust]
      have z : (b i && s i)=false := by have := miss i; grind
      rw [z]; simp
    · rfl
  · funext i
    split
    · congr 1
      funext j
      simp only [model,readLabel,flip,adjust,arm]
      have aux (x y z t : Bool) :
          (if y ^^ z then (if t ^^ (x ^^ z) then (1:Rat) else 0)
           else 1-(if t ^^ (x ^^ z) then 1 else 0)) =
          (if y then (if t ^^ x then (1:Rat) else 0) else 1-(if t ^^ x then 1 else 0)) := by
        cases x <;> cases y <;> cases z <;> cases t <;> decide +kernel
      rw [show b i=true by assumption,Bool.true_and]
      exact aux _ _ _ _
    · rfl

def fair {m : Nat} (f : Mask m → Rat) := expect (1/2) f

theorem symmetry (s : Mask n) (F : Mask n → Rat) :
    fair (fun u => F (flip u s)) = fair F := by
  have aux (l : List (Fin n)) (u : Mask n) :
      integrate (1/2) (fun a => F (flip a s)) l u = integrate (1/2) F l (flip u s) := by
    induction l generalizing u with
    | nil => rfl
    | cons i l ih =>
      have e (b : Bool) : flip (fun j => if j=i then b else u j) s =
          fun j => if j=i then b ^^ s i else flip u s j := by
        funext j
        by_cases h : j=i <;> simp [h,flip]
      rw [integrate,integrate,ih,ih,e,e]
      cases s i <;> simp only [Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false]
      · have : (1:Rat)/2=1-1/2 := by decide +kernel
        grind
  have forget (l : List (Fin n)) (u v : Mask n) (eq : ∀ i, i ∉ l → u i=v i) :
      integrate (1/2) F l u = integrate (1/2) F l v := by
    induction l generalizing u v with
    | nil =>
      have : u=v := funext fun i => eq i (by simp)
      rw [this]
    | cons i l ih =>
      rw [integrate,integrate]
      have t (b : Bool) := ih (fun j => if j=i then b else u j) (fun j => if j=i then b else v j)
        (by intro j hj; split <;> grind)
      rw [t,t]
  unfold fair expect
  rw [aux]
  exact forget _ _ _ (by simp)

theorem linear (p A B : Rat) (f g : Mask n → Rat) :
    expect p (fun a => A*f a+B*g a)=A*expect p f+B*expect p g := by
  have aux (l : List (Fin n)) (a : Mask n) :
      integrate p (fun b => A*f b+B*g b) l a =
      A*integrate p f l a + B*integrate p g l a := by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih => rw [integrate,integrate,integrate,ih,ih]; grind
  exact aux _ _

theorem order (p : Rat) (hp : unit p) (f g : Mask n → Rat) (h : ∀ a, f a≤g a) :
    expect p f≤expect p g := by
  have aux (l : List (Fin n)) (a : Mask n) : integrate p f l a≤integrate p g l a := by
    induction l generalizing a with
    | nil => exact h a
    | cons i l ih =>
      have t := times hp.1 (ih (fun j => if j=i then true else a j))
      have d := times (show 0≤1-p by have := hp.2; grind) (ih (fun j => if j=i then false else a j))
      rw [integrate,integrate]
      grind
  exact aux _ _

theorem add (p : Rat) (f g : Mask n → Rat) :
    expect p (fun a => f a + g a) = expect p f + expect p g := by
  simpa only [Rat.one_mul] using linear p 1 1 f g

theorem pureE (p x : Rat) : expect p (fun _ : Mask n => x)=x := by
  have aux (l : List (Fin n)) (a : Mask n) : integrate p (fun _ => x) l a=x := by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih => rw [integrate,ih,ih]; grind
  exact aux _ _

def signs (group : Fin n → Fin k) (v : Mask k) := fun i => v (group i)
def hidden (group : Fin n → Fin k) (s v : Mask k) :=
  sumOn (allI n) (fun i => if s (group i) then sign (v (group i)) else 0)
def loss (e : Data n → Rat) (a b : Mask n) (group : Fin n → Fin k)
    (v : Mask k) (u : Mask n) :=
  let w := model u (signs group v)
  (e (observe w a b)-effect w)^2

theorem shift (group : Fin n → Fin k) (s v : Mask k) :
    sumOn (allI n) (fun i => sign (v (group i))) -
    sumOn (allI n) (fun i => sign (flip v s (group i))) = 2*hidden group s v := by
  unfold hidden sumOn
  induction allI n with
  | nil => simp; grind
  | cons i l ih =>
    have z (x y : Bool) : sign x-sign (x ^^ y)=2*(if y then sign x else 0) := by
      cases x <;> cases y <;> decide +kernel
    have t := z (v (group i)) (s (group i))
    simp only [List.map_cons,List.sum_cons,flip] at ih ⊢
    grind

theorem sqPos (x : Rat) : 0≤x^2 := by
  by_cases h : 0≤x
  · have := Rat.mul_nonneg h h; grind
  · have y : 0≤ -x := by grind
    have := Rat.mul_nonneg y y; grind

theorem two (hn : 0<(n:Rat)) (e : Data n → Rat) (a b : Mask n)
    (group : Fin n → Fin k) (s v : Mask k) (u : Mask n)
    (miss : ∀ i, a i → b i → s (group i)=false) :
    2*(hidden group s v)^2 ≤ (n:Rat)^2*(loss e a b group v u +
      loss e a b group (flip v s) (flip u (adjust b (signs group s))) ) := by
  have eq := invisible a b u (signs group v) (signs group s) miss
  have mul (f : Fin n → Rat) : (n:Rat)*mean f=sumOn (allI n) f := by
    have := Rat.div_mul_cancel (a:=sumOn (allI n) f) (show (n:Rat)≠0 by grind)
    change (n:Rat)*(sumOn (allI n) f/n)=_
    grind
  have aux (x y z h : Rat) (d : (n:Rat)*y-n*z=2*h) :
      2*h^2≤(n:Rat)^2*((x-y)^2+(x-z)^2) := by
    have := sqPos ((n:Rat)*(2*x-y-z))
    have eqn : 2*((n:Rat)^2*((x-y)^2+(x-z)^2)) =
        ((n:Rat)*y-n*z)^2 + ((n:Rat)*(2*x-y-z))^2 := by grind
    rw [d] at eqn
    have le : (2*h)^2 ≤ 2*((n:Rat)^2*((x-y)^2+(x-z)^2)) := by rw [eqn]; grind
    have t : (2*h)^2=2*(2*h^2) := by grind
    rw [t] at le
    exact cancelPos (by decide +kernel) le
  change observe (model _ (signs group (flip v s))) _ _ = _ at eq
  unfold loss
  simp only [eq,contrast]
  apply aux
  rw [mul,mul]
  exact shift _ _ _

theorem scale (p c : Rat) (F : Mask n → Rat) :
    expect p (fun a => c*F a)=c*expect p F := by
  simpa only [Rat.zero_mul,Rat.add_zero] using linear p c 0 F F

theorem posterior (hn : 0<(n:Rat)) (e : Data n → Rat) (a b : Mask n)
    (group : Fin n → Fin k) (s : Mask k)
    (miss : ∀ i, a i → b i → s (group i)=false) :
    fair (fun v => (hidden group s v)^2) ≤
      (n:Rat)^2*fair (fun v => fair (loss e a b group v)) := by
  let F := fun v => fair (loss e a b group v)
  have hp : unit (1/2) := by unfold unit; decide +kernel
  have each (v : Mask k) : 2*(hidden group s v)^2 ≤ (n:Rat)^2*(F v + F (flip v s)) := by
    have t := order _ hp _ _ (two hn e a b group s v · miss)
    rw [pureE,scale,add] at t
    have q := symmetry (adjust b (signs group s)) (loss e a b group (flip v s))
    unfold fair at q
    rw [q] at t
    exact t
  have z := order _ hp _ _ each
  rw [scale,scale,add] at z
  have r := symmetry s F
  unfold fair at r
  rw [r] at z
  change _ ≤ (n:Rat)^2*fair F
  unfold fair
  grind
#print axioms posterior

theorem sumExpect (p : Rat) (xs : List (Fin n)) (F : Mask k → Fin n → Rat) :
    expect p (fun a => sumOn xs (F a)) = sumOn xs (fun i => expect p (fun a => F a i)) := by
  unfold sumOn
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,pureE]
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,add,ih]

theorem sumMul (xs : List (Fin n)) (f : Fin n → Rat) (y : Rat) :
    sumOn xs f*y=sumOn xs (fun i => f i*y) := by
  unfold sumOn
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem expand (xs : List (Fin n)) (f : Fin n → Rat) :
    (sumOn xs f)^2=sumOn xs (fun i => sumOn xs (fun j => f j*f i)) := by
  rw [show (sumOn xs f)^2=sumOn xs f*sumOn xs f by grind,sumMul]
  unfold sumOn
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [show f i*(xs.map f).sum=(xs.map f).sum*f i by grind]
  exact sumMul _ _ _

def bit (s v : Mask k) (i : Fin k) := if s i then sign (v i) else 0

theorem cross (s : Mask k) (i j : Fin k) :
    fair (fun v => bit s v j * bit s v i) = if j=i ∧ s i then 1 else 0 := by
  by_cases e : j=i
  · subst j
    have t (v : Mask k) : bit s v i * bit s v i = if s i then 1 else 0 := by
      unfold bit sign
      grind
    simp only [t,fair,pureE,true_and]
  · let m := fun l => decide (l=i)
    let f := fun v => bit s v j * bit s v i
    have z := symmetry m f
    have a (v : Mask k) : f (flip v m) = (-1)*f v := by
      simp [f,flip,m,bit,sign,e]
      grind
    unfold fair at z
    simp only [a,scale] at z
    simp only [e,false_and,ite_false]
    change expect (1/2) f=0
    grind

def pairs (group : Fin n → Fin k) (s : Mask k) :=
  sumOn (allI n) fun i => sumOn (allI n) fun j =>
    if group j=group i ∧ s (group i) then 1 else 0

theorem pairCount (group : Fin n → Fin k) (s : Mask k) :
    fair (fun v => (hidden group s v)^2)=pairs group s := by
  unfold fair hidden pairs
  simp only [expand,sumExpect]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact cross s _ _
#print axioms pairCount

theorem commute (p q : Rat) (F : Mask n → Mask k → Rat) :
    (expect p fun a => expect q (F a)) = expect q (fun b => expect p (fun a => F a b)) := by
  have aux (xs : List (Fin n)) (u : Mask n) :
      integrate p (fun a => expect q (F a)) xs u =
        expect q (fun b => integrate p (fun a => F a b) xs u) := by
    induction xs generalizing u with
    | nil => rfl
    | cons i xs ih =>
      rw [integrate,ih,ih]
      simp only [integrate,linear]
  exact aux _ _

theorem attain (F : Mask n → Rat) : ∃ u, fair F ≤ F u := by
  have aux (xs : List (Fin n)) (u : Mask n) : ∃ v, integrate (1/2) F xs u ≤ F v := by
    induction xs generalizing u with
    | nil => exact ⟨u, Rat.le_refl⟩
    | cons i xs ih =>
      obtain ⟨v,hv⟩ := ih (fun j => if j=i then true else u j)
      obtain ⟨w,hw⟩ := ih (fun j => if j=i then false else u j)
      rw [integrate]
      have h : 0≤(1:Rat)/2 := by decide +kernel
      have g : 0≤1-(1:Rat)/2 := by decide +kernel
      by_cases q : F v≤F w
      · have := times h (Rat.le_trans hv q)
        have := times g hw
        exact ⟨w,by grind⟩
      · have := times g (Rat.le_trans hw (show F w≤F v by grind))
        have := times h hv
        exact ⟨v,by grind⟩
  exact aux _ _

theorem swapPanels (p q : Rat) (F : Mask n → Mask n → Mask k → Rat) :
    (expect p fun a => expect q fun b => fair (F a b)) =
      fair (fun v => expect p fun a => expect q fun b => F a b v) := by
  unfold fair
  have h (a : Mask n) := commute q (1/2) (F a)
  simp only [h]
  exact commute _ _ _

theorem blockLower (hn : 0<n) (p q G H : Rat) (hp : unit p) (hq : unit q)
    (g : unit G) (h : unit H) (group : Fin n → Fin k) (e : Data n → Rat)
    (s : Mask n → Mask n → Mask k)
    (miss : ∀ a b i, a i → b i → s a b (group i)=false) :
    ∃ w, valid w G H ∧
      (expect p fun a => expect q fun b => pairs group (s a b)) ≤ (n:Rat)^2*risk p q e w := by
  have nz := Rat.natCast_pos.mpr hn
  let F := fun a b v => fair (loss e a b group v)
  have hh (a b : Mask n) : pairs group (s a b) ≤ (n:Rat)^2 * fair (F a b) := by
    rw [← pairCount]
    exact posterior nz e a b group _ (miss a b)
  have lo := order p hp _ _ (fun a => order q hq _ _ (hh a))
  simp only [scale] at lo
  rw [swapPanels p q F] at lo
  obtain ⟨v,hv⟩ := attain (fun v => expect p fun a => expect q fun b => F a b v)
  unfold F at hv
  have z := swapPanels p q (fun a b => loss e a b group v)
  rw [z] at hv
  obtain ⟨u,hu⟩ := attain (fun u => expect p fun a => expect q fun b => loss e a b group v u)
  refine ⟨model u (signs group v),legal hn _ _ g h,?_⟩
  exact Rat.le_trans lo (times (by have := Rat.mul_pos nz nz; grind) (Rat.le_trans hv hu))
end Boundless.Curated.CS_H_CI_0086.Prior
#print axioms Boundless.Curated.CS_H_CI_0086.Prior.blockLower
