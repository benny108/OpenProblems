import OneSided

/- A randomized threshold for paired blocks. The only external input to
   the power bound is the homogeneous binomial inequality stated below. -/
namespace Threshold
open Stopped OneSided
def good (xs : List Rat) := ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1
def score (j : Int) : Rat := if j < 0 then 1 else if j = 0 then 2/3 else 0
def law : List Rat → Int → Rat
  | [], j => score j
  | x::xs, j => (1-x)*law xs j + x*law xs (j-1)

theorem reorder {xs ys : List Rat} (h : xs.Perm ys) (j : Int) :
    xs.sum = ys.sum ∧ law xs j = law ys j := by
  induction h generalizing j with
  | nil => exact ⟨rfl,rfl⟩
  | cons x _ ih => simp only [List.sum_cons, law, (ih j).1, (ih j).2, (ih (j-1)).2]; grind
  | swap => simp only [List.sum_cons,law]; grind
  | trans _ _ a b => exact ⟨(a j).1.trans (b j).1, (a j).2.trans (b j).2⟩

theorem slope {xs : List Rat} (h : good xs) (j : Int) :
    law xs j ≤ law xs (j-1) := by
  induction xs generalizing j with
  | nil => simp only [law,score]; split <;> split <;> grind
  | cons x xs ih =>
    simp only [good,List.forall_mem_cons] at h
    have a := Rat.mul_nonneg (a:=1-x) (b:=law xs (j-1)-law xs j) (by grind) (by have := ih h.2 j; grind)
    have b := Rat.mul_nonneg (a:=x) (b:=law xs (j-1-1)-law xs (j-1)) h.1.1 (by have := ih h.2 (j-1); grind)
    simp only [law]; grind

theorem trim {xs : List Rat} (h : good xs) (v : Rat) (hv : 0 ≤ v)
    (hs : v ≤ xs.sum) (j : Int) :
    ∃ ys, good ys ∧ ys.sum = v ∧ law ys j ≤ law xs j := by
  induction xs with
  | nil => exact ⟨[],h,by grind,by grind⟩
  | cons x xs ih =>
    simp only [good,List.forall_mem_cons] at h
    simp only [List.sum_cons] at hs
    by_cases e : v ≤ xs.sum
    · obtain ⟨ys,hy,sy,ly⟩ := ih h.2 e
      have := Rat.mul_nonneg (a:=x) (b:=law xs (j-1)-law xs j) h.1.1 (by have := slope h.2 j; grind)
      exact ⟨ys,hy,sy,by rw [law]; grind⟩
    · have := Rat.mul_nonneg (a:=x-(v-xs.sum)) (b:=law xs (j-1)-law xs j)
        (by grind) (by have := slope h.2 j; grind)
      refine ⟨(v-xs.sum)::xs,?_,?_,?_⟩
      · simp only [good,List.forall_mem_cons]; exact ⟨by grind,h.2⟩
      · rw [List.sum_cons]; grind
      · simp only [law]; grind

-- At fixed x+y the expected score is affine in xy.
def curvature (zs : List Rat) (j : Int) :=
  law zs j - 2*law zs (j-1) + law zs (j-1-1)

theorem comparePair (x y u v : Rat) (zs : List Rat) (j : Int)
    (s : x+y=u+v) (h : 0 ≤ (x*y-u*v)*curvature zs j) :
    law (u::v::zs) j ≤ law (x::y::zs) j := by
  have t := congrArg (fun a => a*(law zs (j-1)-law zs j)) s
  unfold curvature at h
  simp only [law]
  grind

theorem balance (xs : List Rat) (c : Rat) :
    ((∀ x ∈ xs, c ≤ x) → c*xs.length ≤ xs.sum ∧
      (c*xs.length = xs.sum → ∀ x ∈ xs, x=c)) ∧
    ((∀ x ∈ xs, x ≤ c) → xs.sum ≤ c*xs.length ∧
      (c*xs.length = xs.sum → ∀ x ∈ xs, x=c)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons,List.sum_cons,List.length_cons,Rat.natCast_add]
    constructor
    · intro h; have := ih.1 h.2; grind
    · intro h; have := ih.2 h.2; grind

-- Classical input. This is a hypothesis, restricted to identical trials
-- and an integer mean. It includes the elementary deterministic cases.
def BinomialBound : Prop :=
  ∀ (xs : List Rat) (j : Int) (c : Rat), good xs →
    (∀ x ∈ xs, x = c) → xs.sum = (j:Rat) → 1/2 ≤ law xs j

theorem extractPair {xs : List Rat} {c : Rat} (hm : c*xs.length = xs.sum)
    (hd : ¬ ∀ x ∈ xs, x=c) :
    ∃ x y zs, x<c ∧ c<y ∧ xs.Perm (x::y::zs) := by
  have u : ∃ x ∈ xs, x<c := by
    apply Classical.byContradiction
    intro h
    exact hd (((balance xs c).1 (by grind)).2 hm)
  have v : ∃ y ∈ xs, c<y := by
    apply Classical.byContradiction
    intro h
    exact hd (((balance xs c).2 (by grind)).2 hm)
  obtain ⟨x,hx,ax⟩ := u
  obtain ⟨y,hy,ay⟩ := v
  have p := List.perm_cons_erase hx
  have m := p.mem_iff.mp hy
  have k : y ∈ xs.erase x := by grind
  exact ⟨x,y,_,ax,ay,p.trans ((List.perm_cons_erase k).cons x)⟩

-- Each step either removes a deterministic trial or fixes one more
-- probability at the overall mean c. This needs no compactness argument.
def claim (n : Nat) : Prop :=
  ∀ (xs : List Rat) (j : Int), xs.length ≤ n → good xs →
    xs.sum = (j:Rat) → 1/2 ≤ law xs j

theorem compress (base : BinomialBound) {n : Nat} (short : claim n)
    (c : Rat) (j : Int) (fuel : Nat) (xs fixed : List Rat)
    (len : (xs++fixed).length = n+1) (left : xs.length ≤ fuel)
    (hf : ∀ x ∈ fixed, x=c) (av : c*xs.length = xs.sum)
    (ok : good (xs++fixed)) (mean : (xs++fixed).sum = (j:Rat)) :
    1/2 ≤ law (xs++fixed) j := by
  induction fuel generalizing xs fixed with
  | zero =>
    have e : xs=[] := by simp_all
    subst xs
    exact base _ _ c ok (by simpa) mean
  | succ fuel ih =>
    by_cases hd : ∀ x ∈ xs, x=c
    · exact base _ _ c ok (by simp only [List.mem_append]; grind) mean
    obtain ⟨x,y,z,hx,hy,perm⟩ := extractPair av hd
    have p := perm.append_right fixed
    have l := p.length_eq
    have l' := perm.length_eq
    have a := (reorder perm j).1
    have b := (reorder p j).1
    have g : good ((x::y::z)++fixed) := fun t ht => ok t (p.mem_iff.mpr ht)
    rw [(reorder p j).2]
    simp only [List.cons_append,List.length_cons,List.sum_cons] at l l' a b ⊢
    simp only [good,List.cons_append,List.forall_mem_cons] at g
    have x0 := g.1.1
    have y1 := g.2.1.2
    have gz : good (z++fixed) := g.2.2
    by_cases hc : 0 ≤ curvature (z++fixed) j
    · by_cases hs : x+y ≤ 1
      · have t := comparePair x y 0 (x+y) (z++fixed) j (by grind)
          (Rat.mul_nonneg (by have := Rat.mul_nonneg x0 g.2.1.1; grind) hc)
        have r := short ((x+y)::(z++fixed)) j (by simp only [List.length_cons]; omega)
          (by simp only [good,List.forall_mem_cons]; exact ⟨by grind,gz⟩) (by rw [List.sum_cons]; grind)
        rw [law] at t
        grind
      · have t := comparePair x y 1 (x+y-1) (z++fixed) j (by grind)
          (Rat.mul_nonneg (by have := Rat.mul_nonneg (a:=1-x) (b:=1-y) (by grind) (by grind); grind) hc)
        have r := short ((x+y-1)::(z++fixed)) (j-1) (by simp only [List.length_cons]; omega)
          (by simp only [good,List.forall_mem_cons]; exact ⟨by grind,gz⟩)
          (by rw [List.sum_cons,Rat.intCast_sub,Rat.intCast_one]; grind)
        rw [law] at t
        grind
    · have t := comparePair x y c (x+y-c) (z++fixed) j (by grind) (by
        have h := Rat.mul_nonneg (a:=c-x) (b:=y-c) (by grind) (by grind)
        have := Rat.mul_nonneg h (b := -curvature (z++fixed) j) (by grind)
        grind)
      have q := List.perm_cons_append_cons c (List.Perm.refl (((x+y-c)::z)++fixed))
      have e := (reorder q j).1
      have gg : good (c::(((x+y-c)::z)++fixed)) := by
        simp only [good,List.cons_append,List.forall_mem_cons]; exact ⟨by grind,by grind,gz⟩
      have r := ih ((x+y-c)::z) (c::fixed)
        (by simp only [List.length_append,List.length_cons] at len l l' ⊢; omega)
        (by rw [List.length_cons]; omega)
        (by simpa using hf)
        (by rw [l'] at av
            simp only [List.length_cons,Rat.natCast_add,List.sum_cons] at av ⊢
            grind)
        (fun u hu => gg u (q.mem_iff.mpr hu))
        (by rw [← e]; simp only [List.sum_cons,List.cons_append]; grind)
      rw [← (reorder q j).2] at r
      simp only [List.cons_append] at r
      exact Rat.le_trans r t

theorem integerMean (base : BinomialBound) (n : Nat) : claim n := by
  induction n with
  | zero =>
    intro xs j len ok mean
    have e : xs=[] := by simpa using len
    exact base _ _ 0 ok (by simp [e]) mean
  | succ n ih =>
    intro xs j len ok mean
    by_cases e : xs.length ≤ n
    · exact ih xs j e ok mean
    have pos : 0 < (xs.length:Rat) := Rat.natCast_pos.mpr (by omega)
    let c := xs.sum/(xs.length:Rat)
    have av : c*xs.length=xs.sum := Rat.div_mul_cancel (by grind)
    simpa using compress base ih c j xs.length xs [] (by simp; omega)
      (by omega) (by simp) av (by simpa) (by simpa)

theorem bernoulli (base : BinomialBound) {xs : List Rat} (ok : good xs)
    (j : Int) (hj : 0 ≤ (j:Rat)) (mean : (j:Rat) ≤ xs.sum) :
    1/2 ≤ law xs j := by
  obtain ⟨ys,hy,sy,ly⟩ := trim ok j hj mean j
  exact Rat.le_trans (integerMean base ys.length ys j (by omega) hy sy) ly

def successProb (a b : Pair) : Rat := (1+gap a*gap b)/2
def probs : World → List Rat
  | a::b::w => successProb a b :: probs w
  | _ => []

def agree (o p : Obs) : Bool := (o.1 == o.2) == (p.1 == p.2)
def rule (q : Rat) (j : Int) : Rule
  | o::p::os => if agree o p then rule q (j-1) os else rule q j os
  | _ => q * score j

theorem byTwos {α : Type} {motive : List α → Prop}
    (nil : motive []) (singleton : ∀ a, motive [a])
    (cons_cons : ∀ a b xs, motive xs → motive (a::b::xs)) :
    ∀ xs, motive xs
  | [] => nil
  | [a] => singleton a
  | a::b::xs => cons_cons a b xs (byTwos nil singleton cons_cons xs)

theorem legal {q : Rat} (h : 0 ≤ q ∧ q ≤ 1) (j : Int) : randomRule (rule q j) := by
  intro os
  induction os using byTwos generalizing j with
  | nil =>
    simp only [rule,score]; repeat' split
    all_goals grind
  | singleton =>
    simp only [rule,score]; repeat' split
    all_goals grind
  | cons_cons a b os ih =>
    rw [rule]; split
    · exact ih _
    · exact ih _

theorem block (a b : Pair) (A B : Rat) :
    draw a (fun o => draw b (fun p => if agree o p then A else B)) =
    (1-successProb a b)*B + successProb a b*A := by
  simp [draw,agree,successProb,gap]
  grind

theorem raw (q : Rat) (w : World) (j : Int) :
    reject w (rule q j) = q * law (probs w) j := by
  induction w using byTwos generalizing j with
  | nil => rfl
  | singleton a =>
    simp only [reject,rule,draw,probs,law]; grind
  | cons_cons a b w ih =>
    have e : ∀ o p, reject w (fun os => rule q j (o::p::os)) =
        if agree o p then q*law (probs w) (j-1) else q*law (probs w) j := by
      intro o p
      by_cases h : agree o p
      · simp only [rule,h,ite_true]; exact ih _
      · simp only [rule,h]; exact ih _
    rw [reject]
    simp only [reject,e,block,probs,law]
    grind

theorem validProb {a b : Pair} (ha : valid a) (hb : valid b) :
    0 ≤ successProb a b ∧ successProb a b ≤ 1 := by
  have g : -1 ≤ gap a ∧ gap a ≤ 1 ∧ -1 ≤ gap b ∧ gap b ≤ 1 := by
    unfold valid at ha hb; unfold gap; grind
  have u := Rat.mul_nonneg (a:=1-gap a) (b:=1-gap b) (by grind) (by grind)
  have v := Rat.mul_nonneg (a:=1+gap a) (b:=1+gap b) (by grind) (by grind)
  have s := Rat.mul_nonneg (a:=1-gap a) (b:=1+gap b) (by grind) (by grind)
  have t := Rat.mul_nonneg (a:=1+gap a) (b:=1-gap b) (by grind) (by grind)
  unfold successProb; grind

def fairScore (n : Nat) (j : Int) := (2*bin n j + bin n (j+1))/3

theorem distribution {n : Nat} {w : World} (h : allowed n w) :
    good (probs w) ∧ (probs w).sum = ((n:Rat)+signal w)/2 ∧
    ((∀ a ∈ w, gap a = 0) → ∀ j, law (probs w) j = fairScore n j) := by
  induction n generalizing w with
  | zero =>
    have e : w=[] := by have := h.1; simpa using this
    subst w
    refine ⟨by simp [probs,good],by simp [probs,signal]; grind,?_⟩
    intro _ j
    simp only [probs,law,fairScore,bin,score]
    repeat' split
    all_goals grind
  | succ n ih =>
    rcases h with ⟨hl,hg⟩
    cases w with
    | nil => simp at hl
    | cons a w =>
      cases w with
      | nil => simp at hl; omega
      | cons b w =>
        simp only [List.length_cons] at hl
        simp only [List.forall_mem_cons] at hg
        obtain ⟨g,s,f⟩ := ih (w:=w) ⟨by omega,hg.2.2⟩
        refine ⟨?_,?_,?_⟩
        · simp only [probs,good,List.forall_mem_cons]
          exact ⟨validProb hg.1 hg.2.1,g⟩
        · simp only [probs,List.sum_cons,successProb,signal,s,Rat.natCast_add]; grind
        · intro hz j
          simp only [List.forall_mem_cons] at hz
          simp only [probs,law,successProb,hz.1,f hz.2.2,fairScore,bin]
          rw [show j-1+1=j by omega,show j+1-1=j by omega]
          grind

theorem level {q : Rat} {j : Int} {n : Nat} {w : World} (h : nullLaw n w) :
    reject w (rule q j) = q*fairScore n j := by
  rw [raw,(distribution h.1).2.2 h.2]

theorem power (base : BinomialBound) {q tau kappa : Rat} {j : Int}
    {n : Nat} {w : World} (hq : 0 ≤ q) (hj : 0 ≤ (j:Rat))
    (cut : (j:Rat) ≤ ((n:Rat)+tau)/2) (h : alternative n tau kappa w) :
    q/2 ≤ reject w (rule q j) := by
  obtain ⟨g,s,_⟩ := distribution h.1
  have r := bernoulli base g j hj (by have := h.2.1; grind)
  rw [raw]
  have := Rat.mul_le_mul_of_nonneg_left r hq
  grind

#print axioms compress
#print axioms integerMean
#print axioms bernoulli
#print axioms legal
#print axioms raw
#print axioms distribution
#print axioms level
#print axioms power
end Threshold
