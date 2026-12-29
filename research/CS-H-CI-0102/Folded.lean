import Init

/-! Folded sign counts. A block is a list of rational means. Its expectation
    is a direct expansion over independent signs with P(+1) = (1+t)/2. -/
namespace Folded

inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Each R [] []
  | cons {a b as bs} : R a b → Each R as bs → Each R (a :: as) (b :: bs)

def walk : List Rat → (Int → Rat) → Int → Rat
  | [], f, k => f k
  | t::ts, f, k => ((1+t)*walk ts f (k+1) + (1-t)*walk ts f (k-1))/2

def radial (f : Int → Rat) :=
  (∀ k, f (-k) = f k) ∧ (∀ k : Int, 0 ≤ k → f (k-1) ≤ f (k+1))

def smooth (f : Int → Rat) (k : Int) := (f (k+1)+f (k-1))/2

theorem smooth_radial {f} (h : radial f) : radial (smooth f) := by
  constructor
  · intro k
    unfold smooth
    rw [show -k+1 = -(k-1) by omega,show -k-1 = -(k+1) by omega,h.1,h.1]
    grind
  intro k hk
  by_cases e : k = 0
  · subst k
    unfold smooth
    have a := h.1 2
    norm_cast
    grind
  have a := h.2 (k-1) (by omega)
  have b := h.2 (k+1) (by omega)
  unfold smooth
  grind

theorem smoothing (x : List Rat) (f : Int → Rat) (k : Int) :
    walk x (smooth f) k = (walk x f (k+1)+walk x f (k-1))/2 := by
  induction x generalizing k with
  | nil => rfl
  | cons t ts ih =>
    simp only [walk,ih]
    rw [show k-1+1 = k+1-1 by omega]
    grind

theorem shifted (t : Rat) (x : List Rat) (f : Int → Rat) (k : Int) :
    walk (t::x) f k = (1-t)*walk x (smooth f) k + t*walk x f (k+1) := by
  rw [walk,smoothing]
  grind

theorem reflect (x : List Rat) {f : Int → Rat} (h : radial f) (k : Int) :
    walk (x.map (fun t => -t)) f (-k) = walk x f k := by
  induction x generalizing k with
  | nil => exact h.1 k
  | cons t ts ih =>
    simp only [List.map_cons,walk]
    rw [show -k+1 = -(k-1) by omega,show -k-1 = -(k+1) by omega,ih,ih]
    grind

theorem stepUp {x : List Rat} (v : ∀ t ∈ x, 0 ≤ t ∧ t ≤ 1)
    {f} (h : radial f) (k : Int) (hk : 0 ≤ k) :
    walk x f (k-1) ≤ walk x f (k+1) := by
  induction x generalizing f k with
  | nil => exact h.2 k hk
  | cons t ts ih =>
    obtain ⟨a,b⟩ := v t (by simp)
    have tail : ∀ u ∈ ts, 0 ≤ u ∧ u ≤ 1 := fun u h' => v u (by simp [h'])
    rw [shifted,shifted]
    have p := Rat.mul_le_mul_of_nonneg_left
      (ih tail (smooth_radial h) k hk) (show 0 ≤ 1-t by grind)
    have q := Rat.mul_le_mul_of_nonneg_left (ih tail h (k+1) (by omega)) a
    rw [show k-1+1 = k+1-1 by omega]
    grind

def cap (t a : Rat) := -a ≤ t ∧ t ≤ a ∧ 0 ≤ a ∧ a ≤ 1
def target (d t : Rat) := 0 ≤ d ∧ d ≤ t ∧ t ≤ 1

theorem capRight {x y} (u : Each cap x y) : ∀ t ∈ y, 0 ≤ t ∧ t ≤ 1 := by
  induction u with
  | nil => simp
  | cons a _ ih =>
    intro t h
    rcases List.mem_cons.mp h with eq | h'
    · exact eq ▸ a.2.2
    · exact ih _ h'

theorem targetRight {x y} (u : Each target x y) : ∀ t ∈ y, 0 ≤ t ∧ t ≤ 1 := by
  induction u with
  | nil => simp
  | cons a _ ih =>
    intro t h
    rcases List.mem_cons.mp h with eq | h'
    · unfold target at a; grind
    · exact ih _ h'

theorem aligned {x y} (u : Each cap x y) {f} (h : radial f)
    (j k : Int) (hk : 0 ≤ k) (e : j = k ∨ j = -k) :
    walk x f j ≤ walk y f k := by
  induction u generalizing f j k with
  | nil =>
    rcases e with rfl|rfl
    · exact Rat.le_refl
    · rw [walk,walk,h.1]; exact Rat.le_refl
  | @cons t a ts as' ht tail ih =>
    unfold cap at ht
    have lo := stepUp (capRight tail) h k hk
    have pair (i : Int) (he : i = j+1 ∨ i = j-1) :
        walk ts f i ≤ walk as' f (k+1) := by
      by_cases he' : i = k+1 ∨ i = -(k+1)
      · exact ih h i (k+1) (by omega) he'
      · exact Rat.le_trans (ih h i (k-1) (by omega) (by omega)) lo
    have p := Rat.mul_le_mul_of_nonneg_left
      (ih (smooth_radial h) j k hk e) (show 0 ≤ 1-a by grind)
    have q := Rat.mul_le_mul_of_nonneg_left
      (pair (j+1) (by omega)) (show 0 ≤ a+t by grind)
    have r := Rat.mul_le_mul_of_nonneg_left
      (pair (j-1) (by omega)) (show 0 ≤ a-t by grind)
    rw [walk,shifted a]
    rw [smoothing] at p
    grind

theorem increasing {x y} (u : Each target x y) {f} (h : radial f)
    (k : Int) (hk : 0 ≤ k) : walk x f k ≤ walk y f k := by
  induction u generalizing f k with
  | nil => exact Rat.le_refl
  | @cons d t ds ts ht tail ih =>
    unfold target at ht
    have a := Rat.mul_le_mul_of_nonneg_left
      (ih (smooth_radial h) k hk) (show 0 ≤ 1-d by grind)
    have b := Rat.mul_le_mul_of_nonneg_left (ih h (k+1) (by omega)) ht.1
    have c := Rat.mul_le_mul_of_nonneg_left (stepUp (targetRight tail) h k hk)
      (show 0 ≤ t-d by grind)
    rw [shifted,shifted]
    rw [smoothing,smoothing] at a
    rw [smoothing,smoothing]
    grind

def validBlock (x : List Rat) := ∀ t ∈ x, -1 ≤ t ∧ t ≤ 1

theorem walkLe {x} (hx : validBlock x) {f g : Int → Rat} (h : ∀ k, f k ≤ g k)
    (k : Int) : walk x f k ≤ walk x g k := by
  induction x generalizing k with
  | nil => exact h k
  | cons t ts ih =>
    have a := hx t (by simp)
    have v : validBlock ts := fun u hu => hx u (by simp [hu])
    have b := Rat.mul_le_mul_of_nonneg_left (ih v (k+1)) (show 0 ≤ 1+t by grind)
    have c := Rat.mul_le_mul_of_nonneg_left (ih v (k-1)) (show 0 ≤ 1-t by grind)
    rw [walk,walk]
    grind

abbrev Blocks := List (List Rat)
abbrev Rule := List Nat → Rat
def joint : Blocks → Rule → Rat
  | [], rule => rule []
  | x::xs, rule => walk x (fun k => joint xs (fun ks => rule (k.natAbs::ks))) 0

def mono (rule : Rule) := ∀ ks ls, Each (· ≤ ·) ks ls → rule ks ≤ rule ls
def valid (xs : Blocks) := ∀ x ∈ xs, validBlock x
def common (d x : List Rat) := Each target d x ∨ Each target d (x.map (fun t => -t))

theorem jointLe {xs} (hx : valid xs) {f g : Rule} (h : ∀ l, f l ≤ g l) :
    joint xs f ≤ joint xs g := by
  induction xs generalizing f g with
  | nil => exact h []
  | cons x xs ih =>
    rw [joint,joint]
    apply walkLe (hx x (by simp))
    intro k
    exact ih (fun y hy => hx y (by simp [hy])) (fun l => h _)

theorem same (ks : List Nat) : Each (· ≤ ·) ks ks := by
  induction ks with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (by omega) ih

theorem tailMono {f} (h : mono f) (n : Nat) : mono (fun l => f (n::l)) :=
  fun ks ls e => h _ _ (.cons (by omega) e)

theorem jointRadial {xs} (hx : valid xs) {f} (h : mono f) :
    radial (fun k => joint xs (fun ks => f (k.natAbs::ks))) := by
  constructor
  · intro k; simp only [Int.natAbs_neg]
  intro k hk
  apply jointLe hx
  intro ks
  exact h _ _ (.cons (by omega) (same ks))

theorem boundsCap {xs ys} (h : Each (Each cap) xs ys) : valid xs ∧ valid ys := by
  induction h with
  | nil => simp [valid]
  | @cons x y xs ys p _ ih =>
    have vx : validBlock x := by
      clear ih
      induction p with
      | nil => simp [validBlock]
      | cons a _ i =>
        intro t ht
        rcases List.mem_cons.mp ht with eq | ht'
        · unfold cap at a; grind
        · exact i _ ht'
    have vy : validBlock y := by
      intro t ht
      have := capRight p t ht
      grind
    constructor
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h'
      · exact vx
      · exact ih.1 _ h'
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h'
      · exact vy
      · exact ih.2 _ h'

theorem targetValid {x y} (h : Each target x y) : validBlock x ∧ validBlock y := by
  induction h with
  | nil => simp [validBlock]
  | cons a _ ih =>
    unfold target at a
    constructor
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht'
      · grind
      · exact ih.1 t ht'
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht'
      · grind
      · exact ih.2 t ht'

theorem boundsCommon {xs ys} (h : Each common xs ys) : valid xs ∧ valid ys := by
  induction h with
  | nil => simp [valid]
  | @cons x y xs ys p _ ih =>
    have v : validBlock x ∧ validBlock y := by
      rcases p with pos | neg
      · exact targetValid pos
      refine ⟨(targetValid neg).1, ?_⟩
      intro t ht
      have a := (targetValid neg).2 (-t) (List.mem_map.mpr ⟨t,ht,rfl⟩)
      grind
    constructor
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h'
      · exact v.1
      · exact ih.1 _ h'
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h'
      · exact v.2
      · exact ih.2 _ h'

/-- Uniform upper envelope under independent, arbitrarily directed bounded effects. -/
theorem nullUpper {xs caps} (p : Each (Each cap) xs caps) {f} (h : mono f) :
    joint xs f ≤ joint caps f := by
  induction p generalizing f with
  | nil => exact Rat.le_refl
  | @cons x y xs ys a tail ih =>
    rw [joint,joint]
    apply Rat.le_trans (aligned a (jointRadial (boundsCap tail).1 h) 0 0 (by omega) (by omega))
    apply walkLe
    · intro t ht
      have := capRight a t ht
      grind
    intro k
    exact ih (tailMono h k.natAbs)

/-- Uniform lower envelope, allowing a different unknown direction per block. -/
theorem altLower {ds xs} (p : Each common ds xs) {f} (h : mono f) :
    joint ds f ≤ joint xs f := by
  induction p generalizing f with
  | nil => exact Rat.le_refl
  | @cons d x ds xs a tail ih =>
    rw [joint,joint]
    have r := jointRadial (boundsCommon tail).2 h
    have v : validBlock d := by
      rcases a with u|u <;> exact (targetValid u).1
    refine Rat.le_trans (walkLe v (fun k => ih (tailMono h k.natAbs)) 0) ?_
    rcases a with u | u
    · exact increasing u r 0 (by omega)
    have b := increasing u r 0 (by omega)
    have e := reflect x r 0
    rw [show (-(0:Int)) = 0 by omega] at e
    rw [e] at b
    exact b

/-- Randomized upper-tail rule, rejecting with probability q on the boundary. -/
def threshold (score : Rule) (c q : Rat) : Rule := fun ks =>
  if score ks > c then 1 else if score ks = c then q else 0

theorem thresholdMono {score} (h : mono score) (c q : Rat) (v : 0 ≤ q ∧ q ≤ 1) :
    mono (threshold score c q) := by
  intro ks ls hl
  have := h ks ls hl
  unfold threshold
  grind

theorem calibrated {score} (h : mono score) (c q : Rat) (v : 0 ≤ q ∧ q ≤ 1)
    {null caps targets alt : Blocks} (u : Each (Each cap) null caps)
    (l : Each common targets alt) :
    joint null (threshold score c q) ≤ joint caps (threshold score c q) ∧
    joint targets (threshold score c q) ≤ joint alt (threshold score c q) :=
  ⟨nullUpper u (thresholdMono h c q v),altLower l (thresholdMono h c q v)⟩

#print axioms calibrated

def quadratic : Rule
  | [] => 0
  | n :: ns => (n:Rat)^2 + quadratic ns

def maximum : Rule
  | [] => 0
  | n :: ns => max (n:Rat) (maximum ns)

theorem quadraticMono : mono quadratic := by
  intro ks ls e
  induction e with
  | nil => exact Rat.le_refl
  | @cons a b as' bs ab _ ih =>
    have c : (a:Rat) ≤ b := Rat.natCast_le_natCast.mpr ab
    have ha : 0 ≤ (a:Rat) := Rat.natCast_nonneg
    have hb : 0 ≤ (b:Rat) := Rat.natCast_nonneg
    have := Rat.mul_nonneg (show 0 ≤ (b:Rat)-a by grind) (show 0 ≤ (b:Rat)+a by grind)
    rw [quadratic,quadratic]
    grind

theorem maximumMono : mono maximum := by
  intro ks ls e
  induction e with
  | nil => exact Rat.le_refl
  | @cons a b as' bs ab _ ih =>
    have c : (a:Rat) ≤ b := Rat.natCast_le_natCast.mpr ab
    rw [maximum,maximum]
    grind

/-- A pair lists P(Y=1 | unmarked) followed by P(Y=1 | marked). -/
abbrev Pair := Rat × Rat
abbrev Panel := List (List Pair)
def gap (p : Pair) := p.2 - p.1
def effects (p : Panel) := p.map (fun g => g.map gap)

/-- Expand the two fair assignments and both Bernoulli outcomes, retaining only
    one observed assignment and label per pair. -/
def labelWalk : List Pair → (Int → Rat) → Int → Rat
  | [], f, k => f k
  | p::ps, f, k =>
    ((p.2 * labelWalk ps f (k+1) + (1-p.2) * labelWalk ps f (k-1)) +
     (p.1 * labelWalk ps f (k-1) + (1-p.1) * labelWalk ps f (k+1))) / 2

def audit : Panel → Rule → Rat
  | [], f => f []
  | x::xs, f => labelWalk x (fun k => audit xs (fun ks => f (k.natAbs::ks))) 0

theorem reduceWalk (x : List Pair) (f : Int → Rat) (k : Int) :
    labelWalk x f k = walk (x.map gap) f k := by
  induction x generalizing k with
  | nil => rfl
  | cons t ts ih =>
    simp only [labelWalk,ih,List.map_cons,walk,gap]
    grind

theorem reduceAudit (p : Panel) (f : Rule) : audit p f = joint (effects p) f := by
  induction p generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [audit,reduceWalk]
    simp only [effects,List.map_cons,joint] at ih ⊢
    simp only [ih]

/-- Centered assignment probabilities witness attainability of each boundary. -/
def centered (t : Rat) : Pair := ((1-t)/2,(1+t)/2)
def centeredPanel (b : Blocks) := b.map (fun x => x.map centered)
def feasible (p : Panel) := ∀ x ∈ p, ∀ t ∈ x, 0 ≤ t.1 ∧ t.1 ≤ 1 ∧ 0 ≤ t.2 ∧ t.2 ≤ 1

theorem feasibleCentered {b : Blocks} (h : valid b) : feasible (centeredPanel b) := by
  intro x hx t ht
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  have := h g hg a ha
  simp only [centered]
  grind

theorem centeredEffects (b : Blocks) : effects (centeredPanel b) = b := by
  have one (t : Rat) : gap (centered t) = t := by simp only [gap,centered]; grind
  simp [effects,centeredPanel,List.map_map,Function.comp_def,one]

theorem selfCap {x y} (h : Each cap x y) : Each cap y y := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (by unfold cap at *; grind) ih

theorem selfTarget {x y} (h : Each target x y) : Each target x x := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (by unfold target at *; grind) ih

theorem exactSize {p : Panel} {caps : Blocks} (h : Each (Each cap) (effects p) caps)
    {f : Rule} (hf : mono f) :
    audit p f ≤ joint caps f ∧ feasible (centeredPanel caps) ∧
    Each (Each cap) (effects (centeredPanel caps)) caps ∧
    audit (centeredPanel caps) f = joint caps f := by
  rw [reduceAudit,reduceAudit,centeredEffects]
  refine ⟨nullUpper h hf, feasibleCentered (boundsCap h).2, ?_,rfl⟩
  suffices a : ∀ {x y : Blocks}, Each (Each cap) x y → Each (Each cap) y y from a h
  intro x y e
  induction e with
  | nil => exact .nil
  | cons b _ ih => exact .cons (selfCap b) ih

theorem exactPower {p : Panel} {ds : Blocks} (h : Each common ds (effects p))
    {f : Rule} (hf : mono f) :
    joint ds f ≤ audit p f ∧ feasible (centeredPanel ds) ∧
    Each common ds (effects (centeredPanel ds)) ∧
    audit (centeredPanel ds) f = joint ds f := by
  rw [reduceAudit,reduceAudit,centeredEffects]
  refine ⟨altLower h hf, feasibleCentered (boundsCommon h).1, ?_,rfl⟩
  suffices a : ∀ {x y : Blocks}, Each common x y → Each common x x from a h
  intro x y e
  induction e with
  | nil => exact .nil
  | cons b _ ih =>
    apply Each.cons _ ih
    rcases b with z | z <;> exact Or.inl (selfTarget z)

#print axioms exactSize
#print axioms exactPower
#print axioms quadraticMono
#print axioms maximumMono
end Folded
