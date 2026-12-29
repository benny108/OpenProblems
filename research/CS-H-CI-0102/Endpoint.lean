import RawAudit

/- Appendix T. Each raw outcome contains the assignment and the label.
   A rule may randomize after seeing all assignments and labels. -/
open Folded Folded.ThreeRisk
namespace Endpoint

abbrev Law (T : Type) := T → Rat

structure Model (T : Type) where
  ok : T → Prop
  H0 : Law T → Prop
  H1 : Law T → Prop
  empty : T
  legalZero : ok empty
  zeroNull : ∀ P, H0 P → P empty = 0
  zeroAlt : ∀ P, H1 P → P empty = 0

variable {T : Type}

def guarantee (M : Model T) (f : T) (a b : Rat) :=
  M.ok f ∧ (∀ P, M.H0 P → P f ≤ a) ∧ (∀ Q, M.H1 Q → b ≤ Q f)

def optimum (M : Model T) (a b : Rat) :=
  (∃ f, guarantee M f a b) ∧ ∀ f y, guarantee M f a y → y ≤ b

def simpleOpt (M : Model T) (P Q : Law T) (a b : Rat) :=
  (∃ f, M.ok f ∧ P f ≤ a ∧ b ≤ Q f) ∧
  ∀ f, M.ok f → P f ≤ a → Q f ≤ b

-- The majorant bounds arbitrary rules, without any invariance assumption.
def mid (P Q : Law T) : Law T := fun f => (P f + Q f)/2
def linearMid (F : Law T → Rat) :=
  ∀ U V, F (mid U V) = (F U + F V)/2

structure Dual (M : Model T) (P Q : Law T) (s k : Rat) : Prop where
  slope : 0 ≤ s
  pos : ∀ f, M.ok f → 0 ≤ P f
  dom0 : M.H0 P
  dom1 : ∀ F, linearMid F → ∀ b, (∀ R, M.H1 R → b ≤ F R) → b ≤ F Q
  bound : ∀ f, M.ok f → Q f ≤ s*P f+k

variable {M : Model T} {P Q : Law T} {s k a b : Rat}

theorem sharp (d : Dual M P Q s k) {f} (h : guarantee M f a b)
    (e : s*a+k=b) : optimum M a b := by
  refine ⟨⟨f,h⟩,?_⟩
  intro g y hg
  have t := Rat.mul_le_mul_of_nonneg_left (hg.2.1 P d.dom0) d.slope
  have q : y ≤ Q g := d.dom1 (fun R => R g) (fun _ _ => rfl) y hg.2.2
  have := d.bound g hg.1
  grind

abbrev Extra (T : Type) := Obs → Obs → T

def block (x y : Pair) (L : Law T) : Law (Extra T) :=
  fun f => one x (fun i => one y (fun j => L (f i j)))

def extend (M : Model T) : Model (Extra T) where
  ok f := ∀ i j, validObs i → validObs j → M.ok (f i j)
  H0 R := ∃ x y L, validPair x ∧ validPair y ∧ gap x = 0 ∧ gap y = 0 ∧
    M.H0 L ∧ R = block x y L
  H1 R := ∃ x y L, validPair x ∧ validPair y ∧
    ((gap x = 1 ∧ gap y = 1) ∨ (gap x = -1 ∧ gap y = -1)) ∧
    M.H1 L ∧ R = block x y L
  empty _ _ := M.empty
  legalZero _ _ _ _ := M.legalZero
  zeroNull R h := by
    obtain ⟨x,y,L,_,_,_,_,v,rfl⟩ := h
    simp only [block,one,M.zeroNull L v]; grind
  zeroAlt R h := by
    obtain ⟨x,y,L,_,_,_,v,rfl⟩ := h
    simp only [block,one,M.zeroAlt L v]; grind

def gate (M : Model T) (f : T) : Extra T :=
  fun i j => if agree i = agree j then f else M.empty

theorem gateOk {f} (h : M.ok f) : (extend M).ok (gate M f) := by
  intro i j _ _
  unfold gate; split
  · exact h
  · exact M.legalZero

theorem gateValue (M : Model T) (f : T) (L : Law T) (h : L M.empty = 0)
    (x y : Pair) : block x y L (gate M f) = (1+gap x*gap y)/2 * L f := by
  simp [block,gate,agree,one,gap,h]
  grind

theorem gatePower {f} (h : guarantee M f a b) :
    guarantee (extend M) (gate M f) (a/2) b := by
  refine ⟨gateOk h.1,?_,?_⟩
  · rintro R ⟨x,y,L,_,_,g,_,v,rfl⟩
    rw [gateValue M f L (M.zeroNull L v),g]
    have := h.2.1 L v
    grind
  · rintro R ⟨x,y,L,_,_,g,v,rfl⟩
    rw [gateValue M f L (M.zeroAlt L v)]
    have := h.2.2 L v
    rcases g with ⟨u,w⟩|⟨u,w⟩ <;> rw [u,w] <;> grind

def fairBlock (P : Law T) := block (centered 0) (centered 0) P
def signedBlock (Q : Law T) : Law (Extra T) := fun f =>
  (block (centered 1) (centered 1) Q f + block (centered (-1)) (centered (-1)) Q f)/2

theorem fairGate (M : Model T) (f : T) (z : P M.empty = 0) :
    fairBlock P (gate M f) = P f/2 := by
  unfold fairBlock
  rw [gateValue M f P z,gapCenter]
  grind

theorem signedGate (M : Model T) (f : T) (z : Q M.empty = 0) :
    signedBlock Q (gate M f) = Q f := by
  unfold signedBlock
  rw [gateValue M f Q z,gateValue M f Q z,gapCenter,gapCenter]
  grind

theorem fairPos {f : Extra T} (z : ∀ i j, validObs i → validObs j → 0 ≤ P (f i j)) :
    0 ≤ fairBlock P f := by
  have row (i) (hi : validObs i) : 0 ≤ one (centered 0) (fun j => P (f i j)) := by
    have w := z i (1,1) hi ⟨.inl rfl,.inl rfl⟩
    have x := z i (1,-1) hi ⟨.inl rfl,.inr rfl⟩
    have y := z i (-1,1) hi ⟨.inr rfl,.inl rfl⟩
    have a' := z i (-1,-1) hi ⟨.inr rfl,.inr rfl⟩
    simp only [one,centered]; grind
  have w := row (1,1) ⟨.inl rfl,.inl rfl⟩
  have x := row (1,-1) ⟨.inl rfl,.inr rfl⟩
  have y := row (-1,1) ⟨.inr rfl,.inl rfl⟩
  have a' := row (-1,-1) ⟨.inr rfl,.inr rfl⟩
  unfold fairBlock block
  simp only [one,centered] at w x y a' ⊢
  grind

-- At agreement atoms the alternative mass is twice the null mass.
-- At the other atoms only nonnegativity of the null terms is needed.
set_option maxHeartbeats 800000 in
theorem blockBound (hs : 0 ≤ s) (pos : ∀ f, M.ok f → 0 ≤ P f)
    (bound : ∀ f, M.ok f → Q f ≤ s*P f+k) (f : Extra T) (h : (extend M).ok f) :
    signedBlock Q f ≤ 2*s*fairBlock P f+k := by
  have l (i j) (hi : validObs i) (hj : validObs j) :=
    Rat.mul_nonneg hs (pos (f i j) (h i j hi hj))
  have r (i j) (hi : validObs i) (hj : validObs j) := bound (f i j) (h i j hi hj)
  have := r (1,1) (1,1) ⟨.inl rfl,.inl rfl⟩ ⟨.inl rfl,.inl rfl⟩
  have := l (1,1) (1,-1) ⟨.inl rfl,.inl rfl⟩ ⟨.inl rfl,.inr rfl⟩
  have := l (1,1) (-1,1) ⟨.inl rfl,.inl rfl⟩ ⟨.inr rfl,.inl rfl⟩
  have := r (1,1) (-1,-1) ⟨.inl rfl,.inl rfl⟩ ⟨.inr rfl,.inr rfl⟩
  have := l (1,-1) (1,1) ⟨.inl rfl,.inr rfl⟩ ⟨.inl rfl,.inl rfl⟩
  have := r (1,-1) (1,-1) ⟨.inl rfl,.inr rfl⟩ ⟨.inl rfl,.inr rfl⟩
  have := r (1,-1) (-1,1) ⟨.inl rfl,.inr rfl⟩ ⟨.inr rfl,.inl rfl⟩
  have := l (1,-1) (-1,-1) ⟨.inl rfl,.inr rfl⟩ ⟨.inr rfl,.inr rfl⟩
  have := l (-1,1) (1,1) ⟨.inr rfl,.inl rfl⟩ ⟨.inl rfl,.inl rfl⟩
  have := r (-1,1) (1,-1) ⟨.inr rfl,.inl rfl⟩ ⟨.inl rfl,.inr rfl⟩
  have := r (-1,1) (-1,1) ⟨.inr rfl,.inl rfl⟩ ⟨.inr rfl,.inl rfl⟩
  have := l (-1,1) (-1,-1) ⟨.inr rfl,.inl rfl⟩ ⟨.inr rfl,.inr rfl⟩
  have := r (-1,-1) (1,1) ⟨.inr rfl,.inr rfl⟩ ⟨.inl rfl,.inl rfl⟩
  have := l (-1,-1) (1,-1) ⟨.inr rfl,.inr rfl⟩ ⟨.inl rfl,.inr rfl⟩
  have := l (-1,-1) (-1,1) ⟨.inr rfl,.inr rfl⟩ ⟨.inr rfl,.inl rfl⟩
  have := r (-1,-1) (-1,-1) ⟨.inr rfl,.inr rfl⟩ ⟨.inr rfl,.inr rfl⟩
  simp only [signedBlock,fairBlock,block,one,centered]
  grind

theorem blockMid (x y : Pair) (L R : Law T) :
    block x y (mid L R) = mid (block x y L) (block x y R) := by
  funext f
  simp only [block,mid,one]
  grind

theorem liftDual (d : Dual M P Q s k) :
    Dual (extend M) (fairBlock P) (signedBlock Q) (2*s) k where
  slope := by have := d.slope; grind
  pos f h := fairPos (fun i j hi hj => d.pos _ (h i j hi hj))
  dom0 := ⟨centered 0,centered 0,P,pairCenter (by decide) (by decide),
    pairCenter (by decide) (by decide),gapCenter _,gapCenter _,d.dom0,rfl⟩
  dom1 F hF b h := by
    have aux (v : Rat) (hv : v = 1 ∨ v = -1) :
        b ≤ F (block (centered v) (centered v) Q) := by
      apply d.dom1 (fun L => F (block (centered v) (centered v) L)) _ b
      · intro L hL
        have hp : validPair (centered v) := pairCenter (by grind) (by grind)
        apply h
        exact ⟨centered v,centered v,L,hp,hp,by rw [gapCenter]; grind,hL,rfl⟩
      · intro L R
        dsimp only; rw [blockMid,hF]
    have l := aux 1 (.inl rfl)
    have r := aux (-1) (.inr rfl)
    change b ≤ F (mid (block (centered 1) (centered 1) Q)
      (block (centered (-1)) (centered (-1)) Q))
    rw [hF]; grind
  bound := blockBound d.slope d.pos d.bound

-- The centered null with three fair labels is enough for the composite upper bound.
def triple : Model FullTest where
  ok := fullLegal
  H0 P := ∃ x y z, validPair x ∧ validPair y ∧ validPair z ∧ gap x = 0 ∧
    cap (gap y) (1/2) ∧ cap (gap z) (1/2) ∧ P = fullEval x y z
  H1 P := ∃ x y z, validPair x ∧ validPair y ∧ validPair z ∧
    (positive false (1/2) (1/2) (gap x) (gap y) (gap z) ∨
     positive false (1/2) (1/2) (-(gap x)) (-(gap y)) (-(gap z))) ∧ P = fullEval x y z
  empty _ _ _ := 0
  legalZero := by intro x y z _ _ _; grind
  zeroNull R h := by
    obtain ⟨x,y,z,_,_,_,_,_,_,rfl⟩ := h
    simp only [fullEval,one]; grind
  zeroAlt R h := by
    obtain ⟨x,y,z,_,_,_,_,rfl⟩ := h
    simp only [fullEval,one]; grind

def center (x y z : Rat) := fullEval (centered x) (centered y) (centered z)
def fair := center 0 0 0
def alt := mid (center (1/2) (1/2) (1/2)) (center (-1/2) (-1/2) (-1/2))
def capsLaw := mid (center 0 (1/2) (1/2)) (center 0 (-1/2) (-1/2))

theorem fairBase : triple.H0 fair := by
  have v := pairCenter (a:=0) (by decide) (by decide)
  exact ⟨_,_,_,v,v,v,gapCenter _,by rw [gapCenter]; unfold cap; grind,
    by rw [gapCenter]; unfold cap; grind,rfl⟩

theorem endpointAlt (v : Rat) (h : v = 1/2 ∨ v = -1/2) : triple.H1 (center v v v) := by
  have hv : validPair (centered v) := by rcases h with rfl|rfl <;> apply pairCenter <;> decide +kernel
  exact ⟨_,_,_,hv,hv,hv,by rw [gapCenter]; rcases h with rfl|rfl <;> simp [positive] <;> grind,rfl⟩

theorem ev (x y z : Rat) (f : FullTest) :
    center x y z f = eval3 x y z (average f) := centeredLaw _ _ _ _

theorem corners (f : Test) (h : legal f) :
    0 ≤ f 1 1 1 ∧ f 1 1 1 ≤ 1 ∧ 0 ≤ f 1 1 (-1) ∧ f 1 1 (-1) ≤ 1 ∧
    0 ≤ f 1 (-1) 1 ∧ f 1 (-1) 1 ≤ 1 ∧ 0 ≤ f 1 (-1) (-1) ∧ f 1 (-1) (-1) ≤ 1 ∧
    0 ≤ f (-1) 1 1 ∧ f (-1) 1 1 ≤ 1 ∧ 0 ≤ f (-1) 1 (-1) ∧ f (-1) 1 (-1) ≤ 1 ∧
    0 ≤ f (-1) (-1) 1 ∧ f (-1) (-1) 1 ≤ 1 ∧
    0 ≤ f (-1) (-1) (-1) ∧ f (-1) (-1) (-1) ≤ 1 := by
  have a (x y z : Int) (hx : sign x) (hy : sign y) (hz : sign z) := h x y z hx hy hz
  have pos : sign 1 := .inl rfl
  have neg : sign (-1) := .inr rfl
  have := a _ _ _ pos pos pos
  have := a _ _ _ pos pos neg
  have := a _ _ _ pos neg pos
  have := a _ _ _ pos neg neg
  have := a _ _ _ neg pos pos
  have := a _ _ _ neg pos neg
  have := a _ _ _ neg neg pos
  have := a _ _ _ neg neg neg
  grind

theorem bounds (f : FullTest) (h : fullLegal f) :
    0 ≤ fair f ∧ 0 ≤ capsLaw f ∧
    alt f ≤ (3/4)*fair f+1/4 ∧ alt f ≤ (3/5)*capsLaw f+2/5 := by
  have := corners (average f) (averageLegal h)
  simp only [fair,capsLaw,alt,mid,ev,eval3,toss]
  grind

theorem fullDual : Dual triple fair alt (3/4) (1/4) where
  slope := by decide +kernel
  pos f h := (bounds f h).1
  dom0 := fairBase
  dom1 F hm b h := by
    unfold alt
    rw [hm]
    have := h _ (endpointAlt _ (.inl rfl))
    have := h _ (endpointAlt _ (.inr rfl))
    grind
  bound f h := (bounds f h).2.2.1

def scoreTest : Test := fun a b c => 4/5 + (a:Rat)*((b:Rat)+(c:Rat))/10

theorem scoreLaw (x y z : Rat) :
    eval3 x y z scoreTest = 4/5+x*(y+z)/10 := by
  simp [eval3,scoreTest,toss]
  grind

theorem scoreOk : legal scoreTest := by
  intro a b c ha hb hc
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> decide +kernel

theorem via {f} (h : legal f) : fullLegal (viaSigns f) := by
  intro x y z a b c
  exact h _ _ _ (signMul a.1 a.2) (signMul b.1 b.2) (signMul c.1 c.2)

theorem low (x y z : Rat) (h : positive false (1/2) (1/2) x y z) :
    1/2 ≤ x*(y+z) := by
  unfold positive at h
  have := Rat.mul_nonneg (show 0 ≤ x-1/2 by grind) (show 0 ≤ y+z by grind)
  grind

theorem achieve : guarantee triple (viaSigns scoreTest) (4/5) (17/20) := by
  refine ⟨via scoreOk,?_,?_⟩
  · rintro R ⟨x,y,z,_,_,_,h,_,_,rfl⟩
    rw [signLaw,scoreLaw,h]; grind
  · rintro R ⟨x,y,z,_,_,_,h,rfl⟩
    rw [signLaw,scoreLaw]
    rcases h with a|a
    · have := low _ _ _ a; grind
    · have := low _ _ _ a; grind

-- The simple problem has the *same* raw sample space, with fixed mixtures.
def edgeTest : Test := fun a b c => if b = c ∧ a ≠ b then 9/25 else 1

theorem edgeLegal : fullLegal (viaSigns edgeTest) := by
  apply via
  intro x y z _ _ _
  unfold edgeTest
  split <;> decide +kernel

theorem edgeValue :
    capsLaw (viaSigns edgeTest) = 4/5 ∧ alt (viaSigns edgeTest) = 22/25 := by
  simp only [capsLaw,alt,mid,center,signLaw,eval3,toss]
  decide +kernel

structure Simple (M : Model T) (P Q : Law T) (s k a b : Rat) : Prop where
  slope : 0 ≤ s
  pos : ∀ f, M.ok f → 0 ≤ P f
  bound : ∀ f, M.ok f → Q f ≤ s*P f+k
  zeroP : P M.empty = 0
  zeroQ : Q M.empty = 0
  attained : ∃ f, M.ok f ∧ P f = a ∧ Q f = b
  equality : s*a+k = b

theorem simpleBase : Simple triple capsLaw alt (3/5) (2/5) (4/5) (22/25) where
  slope := by decide +kernel
  pos f h := (bounds f h).2.1
  bound f h := (bounds f h).2.2.2
  zeroP := by
    change capsLaw (fun _ _ _ => 0) = 0
    simp only [capsLaw,mid,center,fullEval,one]; grind
  zeroQ := by
    change alt (fun _ _ _ => 0) = 0
    simp only [alt,mid,center,fullEval,one]; grind
  attained := ⟨_,edgeLegal,edgeValue⟩
  equality := by decide +kernel

theorem simpleLift (h : Simple M P Q s k a b) :
    Simple (extend M) (fairBlock P) (signedBlock Q) (2*s) k (a/2) b where
  slope := by have := h.slope; grind
  pos f v := fairPos (fun i j hi hj => h.pos _ (v i j hi hj))
  bound := blockBound h.slope h.pos h.bound
  zeroP := by
    change fairBlock P (fun _ _ => M.empty) = 0
    simp only [fairBlock,block,one,h.zeroP]; grind
  zeroQ := by
    change signedBlock Q (fun _ _ => M.empty) = 0
    simp only [signedBlock,block,one,h.zeroQ]; grind
  attained := by
    obtain ⟨f,hf,m,n⟩ := h.attained
    exact ⟨gate M f,gateOk hf,by rw [fairGate M f h.zeroP,m],by rw [signedGate M f h.zeroQ,n]⟩
  equality := by have := h.equality; grind

theorem simpleSharp (d : Simple M P Q s k a b) : simpleOpt M P Q a b := by
  obtain ⟨f,hf,m,n⟩ := d.attained
  refine ⟨⟨f,hf,by rw [m]; exact Rat.le_refl,by rw [n]; exact Rat.le_refl⟩,?_⟩
  intro g hg h
  have := d.bound g hg
  have := d.equality
  have := Rat.mul_le_mul_of_nonneg_left h d.slope
  grind

abbrev Panel := extend (extend (extend (extend triple)))
abbrev nullEndpoint := fairBlock (fairBlock (fairBlock (fairBlock capsLaw)))
abbrev altEndpoint := signedBlock (signedBlock (signedBlock (signedBlock alt)))

theorem composite85 : optimum Panel (1/20) (17/20) := by
  have c := gatePower (gatePower (gatePower (gatePower achieve)))
  have d := liftDual (liftDual (liftDual (liftDual fullDual)))
  rw [show (1/20 : Rat) = 4/5/2/2/2/2 by decide +kernel]
  exact sharp d c (by decide +kernel)

theorem endpoints88 : simpleOpt Panel nullEndpoint altEndpoint (1/20) (22/25) := by
  rw [show (1/20 : Rat) = 4/5/2/2/2/2 by decide +kernel]
  exact simpleSharp (simpleLift (simpleLift (simpleLift (simpleLift simpleBase))))

-- Opposing signs at the two nonzero caps. Averaging this null mixture
-- with the aligned one gives the completely fair centered experiment.
def revA := center 0 (1/2) (-1/2)
def revB := center 0 (-1/2) (1/2)

theorem reverseNull (v : Rat) (h : v = 1/2 ∨ v = -1/2) :
    triple.H0 (center 0 v (-v)) := by
  have c0 := pairCenter (a:=0) (by decide) (by decide)
  have cv : validPair (centered v) := by
    rcases h with rfl|rfl <;> apply pairCenter <;> decide +kernel
  have cw : validPair (centered (-v)) := by
    rcases h with rfl|rfl <;> apply pairCenter <;> decide +kernel
  have a : cap v (1/2) := by rcases h with rfl|rfl <;> unfold cap <;> grind
  have b : cap (-v) (1/2) := by rcases h with rfl|rfl <;> unfold cap <;> grind
  exact ⟨_,_,_,c0,cv,cw,gapCenter _,by rw [gapCenter]; exact a,by rw [gapCenter]; exact b,rfl⟩

theorem mixFair : fair = mid capsLaw (mid revA revB) := by
  funext f
  simp only [fair,mid,capsLaw,revA,revB,ev,eval3,toss]
  grind

def four (P : Law FullTest) := fairBlock (fairBlock (fairBlock (fairBlock P)))

theorem fourNull {L : Law FullTest} (h : triple.H0 L) : Panel.H0 (four L) := by
  have lift {S : Type} {N : Model S} {L : Law S} (m : N.H0 L) :
      (extend N).H0 (fairBlock L) :=
    ⟨centered 0,centered 0,L,pairCenter (by decide) (by decide),
      pairCenter (by decide) (by decide),gapCenter _,gapCenter _,m,rfl⟩
  exact lift (lift (lift (lift h)))

theorem fourMid (L R : Law FullTest) : four (mid L R) = mid (four L) (four R) := by
  unfold four fairBlock
  rw [blockMid,blockMid,blockMid,blockMid]

theorem inflation (f : Extra (Extra (Extra (Extra FullTest)))) (hf : Panel.ok f)
    (size : nullEndpoint f ≤ 1/20) (power : 22/25 ≤ altEndpoint f) :
    ∃ R, Panel.H0 R ∧ 11/200 ≤ R f := by
  have d := liftDual (liftDual (liftDual (liftDual fullDual)))
  have upper : altEndpoint f ≤ (2*(2*(2*(2*(3/4)))))*four fair f+1/4 := d.bound f hf
  rw [mixFair,fourMid,fourMid] at upper
  change four capsLaw f ≤ 1/20 at size
  unfold mid at upper
  have a : triple.H0 revA := by
    unfold revA; rw [show (-1/2:Rat) = -(1/2) by decide +kernel]
    exact reverseNull _ (.inl rfl)
  have b : triple.H0 revB := by
    have h := reverseNull _ (.inr rfl)
    rw [show (-(-1/2):Rat) = 1/2 by decide +kernel] at h
    exact h
  by_cases l : 11/200 ≤ four revA f
  · exact ⟨_,fourNull a,l⟩
  · exact ⟨_,fourNull b,by grind⟩

theorem edgeActual : guarantee triple (viaSigns edgeTest) (22/25) (21/25) := by
  have law (x y z : Rat) :
      eval3 x y z edgeTest = 1 - 4/25*(1+y*z-x*(y+z)) := by
    simp [eval3,toss,edgeTest]
    grind
  refine ⟨edgeLegal,?_,?_⟩
  · rintro R ⟨x,y,z,_,_,_,h,l,r,rfl⟩
    rw [signLaw,law,h]
    unfold cap at l r
    have := Rat.mul_nonneg (show 0 ≤ 1/2-gap y by grind) (show 0 ≤ 1/2-gap z by grind)
    have := Rat.mul_nonneg (show 0 ≤ 1/2+gap y by grind) (show 0 ≤ 1/2+gap z by grind)
    grind
  · rintro R ⟨x,y,z,_,_,_,h,rfl⟩
    rw [signLaw,law]
    have aux (a b c : Rat) (v : positive false (1/2) (1/2) a b c) :
        b*c ≤ a*(b+c) := by
      unfold positive at v
      have := Rat.mul_nonneg (show 0 ≤ a-1/2 by grind) (show 0 ≤ b+c by grind)
      have := Rat.mul_nonneg (show 0 ≤ 1-b by grind) (show 0 ≤ c by grind)
      have := Rat.mul_nonneg (show 0 ≤ 1-c by grind) (show 0 ≤ b by grind)
      grind
    rcases h with u|u
    · have := aux _ _ _ u; grind
    · have := aux _ _ _ u; grind

-- Stronger peers can reduce the power of an endpoint-optimal rule.
def stronger := mid (center (1/2) 1 1) (center (-1/2) (-1) (-1))

def combine (L R : Law T) : Law T := fun f => L f+2*R f

theorem combinedBound (f : FullTest) (v : triple.ok f) :
    combine stronger alt f ≤ 2*capsLaw f+1 := by
  have := corners (average f) (averageLegal v)
  simp only [combine,stronger,alt,capsLaw,mid,ev,eval3,toss]
  grind

theorem combineBlock (L R : Law T) :
    signedBlock (combine L R) = combine (signedBlock L) (signedBlock R) := by
  funext f
  simp only [signedBlock,combine,block,one]
  grind

def belowAlt (M : Model T) (L : Law T) :=
  ∀ F, linearMid F → ∃ R, M.H1 R ∧ F R ≤ F L

theorem strongerFeasible : belowAlt triple stronger := by
  have aux (x y : Rat) (h : (x = 1/2 ∧ y = 1) ∨ (x = -1/2 ∧ y = -1)) :
      triple.H1 (center x y y) := by
    have u : validPair (centered x) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> apply pairCenter <;> decide +kernel
    have v : validPair (centered y) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> apply pairCenter <;> decide +kernel
    refine ⟨_,_,_,u,v,v,?_,rfl⟩
    rw [gapCenter,gapCenter]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [positive] <;> grind
  intro F m
  unfold stronger
  rw [m]
  by_cases h : F (center (1/2) 1 1) ≤ F (center (-1/2) (-1) (-1))
  · exact ⟨_,aux _ _ (.inl ⟨rfl,rfl⟩),by grind⟩
  · exact ⟨_,aux _ _ (.inr ⟨rfl,rfl⟩),by grind⟩

theorem liftBelow {L : Law T} (d : belowAlt M L) :
    belowAlt (extend M) (signedBlock L) := by
  intro F hF
  let W (v : Rat) := block (centered v) (centered v) L
  have aux (v : Rat) (hv : v = 1 ∨ v = -1) (ht : F (W v) ≤ F (signedBlock L)) :
      ∃ R, (extend M).H1 R ∧ F R ≤ F (signedBlock L) := by
    obtain ⟨R,hR,u⟩ := d (fun U => F (block (centered v) (centered v) U))
      (by intro U V; dsimp only; rw [blockMid,hF])
    have hp : validPair (centered v) := pairCenter (by grind) (by grind)
    exact ⟨_,⟨_,_,_,hp,hp,by rw [gapCenter]; grind,hR,rfl⟩,Rat.le_trans u ht⟩
  have w : F (signedBlock L) = (F (W 1)+F (W (-1)))/2 := hF _ _
  by_cases h : F (W 1) ≤ F (W (-1))
  · exact aux 1 (.inl rfl) (by grind)
  · exact aux (-1) (.inr rfl) (by grind)

theorem joinStep {L : Law T} {c : Rat} (h : Simple M P Q s k a b)
    (hc : 0 ≤ c) (u : ∀ f, M.ok f → combine L Q f ≤ c*P f+1)
    (f : Extra T) (v : (extend M).ok f) :
    combine (signedBlock L) (signedBlock Q) f ≤ 2*c*fairBlock P f+1 := by
  rw [← combineBlock]
  exact blockBound hc h.pos u f v

abbrev Raw := Extra (Extra (Extra (Extra FullTest)))

theorem loss (f : Raw) (hf : Panel.ok f)
    (size : nullEndpoint f ≤ 1/20) (power : 22/25 ≤ altEndpoint f) :
    ∃ R, Panel.H1 R ∧ R f ≤ 21/25 := by
  have s1 := simpleLift simpleBase
  have s2 := simpleLift s1
  have s3 := simpleLift s2
  have t1 := joinStep simpleBase (by decide +kernel) combinedBound
  have t2 := joinStep s1 (by decide +kernel) t1
  have t3 := joinStep s2 (by decide +kernel) t2
  have t4 := joinStep s3 (by decide +kernel) t3 f hf
  let W := signedBlock (signedBlock (signedBlock (signedBlock stronger)))
  have u : W f+2*altEndpoint f ≤ 2*(2*(2*(2*2)))*nullEndpoint f+1 := t4
  have h : belowAlt Panel W := liftBelow (liftBelow (liftBelow (liftBelow strongerFeasible)))
  obtain ⟨R,hR,le⟩ := h (fun G => G f) (fun _ _ => rfl)
  exact ⟨R,hR,by grind⟩

def edgeRule := gate (extend (extend (extend triple)))
    (gate (extend (extend triple)) (gate (extend triple) (gate triple (viaSigns edgeTest))))

theorem actualValues :
    guarantee Panel edgeRule (11/200) (21/25) ∧
    nullEndpoint edgeRule = 1/20 ∧ altEndpoint edgeRule = 22/25 := by
  have s1 := simpleLift simpleBase
  have s2 := simpleLift s1
  have s3 := simpleLift s2
  refine ⟨?_,?_,?_⟩
  · rw [show (11/200:Rat)=22/25/2/2/2/2 by decide +kernel]
    exact gatePower (gatePower (gatePower (gatePower edgeActual)))
  · unfold nullEndpoint edgeRule
    rw [fairGate _ _ s3.zeroP,fairGate _ _ s2.zeroP,fairGate _ _ s1.zeroP,
        fairGate _ _ simpleBase.zeroP,edgeValue.1]
    decide +kernel
  · unfold altEndpoint edgeRule
    rw [signedGate _ _ s3.zeroQ,signedGate _ _ s2.zeroQ,signedGate _ _ s1.zeroQ,
        signedGate _ _ simpleBase.zeroQ,edgeValue.2]

#print axioms gateValue
#print axioms blockBound
#print axioms bounds
#print axioms composite85
#print axioms endpoints88
#print axioms inflation
#print axioms combinedBound
#print axioms loss
#print axioms actualValues
end Endpoint
