import Init
-- Bin Huang (@benny108), with OpenAI Codex. CS-E-IR-0037.
-- Standalone mirror of the catalogue definitions, with Nat notation and
-- bijectivity expanded so no external dependencies are needed.
namespace Forest
/-- A transitive tournament given by a ranking. -/
structure TransitiveTournament (n : Nat) where
  rank : Fin n → Fin n
  bij : (∀ x y, rank x = rank y → x = y) ∧ (∀ y, ∃ x, rank x = y)

/-- Edges revealed by querying the items `Q`. -/
def queryOutcome {n : Nat} (T : TransitiveTournament n) (Q : List (Fin n)) : List (Fin n × Fin n) :=
  Q.flatMap fun u => Q.filterMap fun v => if T.rank u < T.rank v then some (u, v) else none

/-- Reachability in `E` within `steps` hops. -/
def reachesIn {n : Nat} (E : List (Fin n × Fin n)) : Nat → Fin n → Fin n → Bool
  | 0, u, v => u == v
  | steps + 1, u, v =>
    reachesIn E steps u v || (List.finRange n).any fun w => E.contains (u, w) && reachesIn E steps w v

/-- Reachability in `E` (at most `n` hops suffice). -/
def reaches {n : Nat} (E : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  reachesIn E n u v

/-- Number of other items that reach `v`. -/
def inReach {n : Nat} (E : List (Fin n × Fin n)) (v : Fin n) : Nat :=
  ((List.finRange n).filter fun u => u != v && reaches E u v).length

/-- Number of other items reached from `v`. -/
def outReach {n : Nat} (E : List (Fin n × Fin n)) (v : Fin n) : Nat :=
  ((List.finRange n).filter fun w => w != v && reaches E v w).length

/-- `v` is resolved: comparable with all `n - 1` other items. -/
def isResolved {n : Nat} (E : List (Fin n × Fin n)) (v : Fin n) : Bool :=
  ((List.finRange n).filter fun u => u != v && (reaches E u v || reaches E v u)).length == n - 1

/-- Sort key `(in-reach, out-reach, id)`. -/
def key {n : Nat} (E : List (Fin n × Fin n)) (v : Fin n) : Nat × Nat × Nat :=
  (inReach E v, outReach E v, v.val)

/-- Strict lexicographic order on triples. -/
def lexLt (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

/-- Insertion of `x` into a list sorted by `k`. -/
def insertBy {n : Nat} (k : Fin n → Nat × Nat × Nat) (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys => if lexLt (k x) (k y) then x :: y :: ys else y :: insertBy k x ys

/-- Insertion sort by `k`, ascending. -/
def sortBy {n : Nat} (k : Fin n → Nat × Nat × Nat) : List (Fin n) → List (Fin n)
  | [] => []
  | v :: vs => insertBy k v (sortBy k vs)

/-- Stopping rule: the first `m` items in key order are resolved. -/
def stops {n : Nat} (m : Nat) (E : List (Fin n × Fin n)) : Bool :=
  ((sortBy (key E) (List.finRange n)).take m).all (isResolved E)

/-- One round: query the first `k` unresolved items in key order. -/
def step {n : Nat} (T : TransitiveTournament n) (k : Nat) (E : List (Fin n × Fin n)) :
    List (Fin n × Fin n) :=
  E ++ queryOutcome T (((sortBy (key E) (List.finRange n)).filter fun v => !(isResolved E v)).take k)

variable {n : Nat}
abbrev Edges (n : Nat) := List (Fin n × Fin n)
inductive Path (E : Edges n) : Fin n → Fin n → Prop
| refl (x) : Path E x x
| cons {x y z} : (x,y) ∈ E → Path E y z → Path E x z

variable {E D : Edges n} {x y z : Fin n} {T : TransitiveTournament n}
def sound (T : TransitiveTournament n) (E : Edges n) :=
  ∀ x y, (x,y) ∈ E → T.rank x < T.rank y

theorem Path.trans (a : Path E x y) (b : Path E y z) : Path E x z := by
  induction a with
  | refl => exact b
  | cons e _ ih => exact .cons e (ih b)

theorem Path.mono (a : Path E x y) (b : E ⊆ D) : Path D x y := by
  induction a with
  | refl => exact .refl _
  | cons e _ ih => exact .cons (b e) ih

theorem pathBound (h : sound T E) (u : Path E x y) :
    T.rank x ≤ T.rank y ∧ ∀ d : Nat, (T.rank y).val ≤ (T.rank x).val + d →
      reachesIn E d x y = true := by
  induction u with
  | refl x =>
    refine ⟨by exact Fin.le_refl _, ?_⟩
    intro d hd
    induction d with
    | zero => simp [reachesIn]
    | succ d ih => simp [reachesIn,ih (by omega)]
  | @cons x y z e _ ih =>
    have lt := h x y e
    obtain ⟨le,ih⟩ := ih
    refine ⟨by omega,?_⟩
    intro d hd
    cases d with
    | zero => omega
    | succ d =>
      rw [reachesIn,Bool.or_eq_true]
      refine Or.inr (List.any_eq_true.mpr ⟨y,List.mem_finRange _,?_⟩)
      simp [e,ih d (by omega)]

theorem spec (h : sound T E) : reaches E x y = true ↔ Path E x y := by
  constructor
  · suffices ∀ d x, reachesIn E d x y = true → Path E x y from this n x
    intro d
    induction d with
    | zero => intro x; simp [reachesIn]; rintro rfl; exact .refl _
    | succ d ih =>
      intro x a
      simp only [reachesIn,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
        List.contains_iff_mem] at a
      rcases a with a|⟨w,_,e,f⟩
      · exact ih _ a
      exact .cons e (ih w f)
  · intro u; exact (pathBound h u).2 _ (by omega)

theorem strictCount (p q : Fin n → Bool) (sub : ∀ a, p a = true → q a = true)
    (w : Fin n) (a : p w = false) (b : q w = true) :
    ((List.finRange n).filter p).length < ((List.finRange n).filter q).length := by
  have aux : ∀ l : List (Fin n), w ∈ l → (l.filter p).length < (l.filter q).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro m
      rcases List.mem_cons.mp m with e|e
      · subst x
        have z : xs.countP p ≤ xs.countP q := List.countP_mono_left (fun y _ => sub y)
        simp only [List.countP_eq_length_filter] at z
        simp [a,b]; omega
      specialize ih e
      have := sub x
      cases g : p x <;> cases f : q x <;> simp_all <;> omega
  exact aux _ (List.mem_finRange _)

theorem priority (h : sound T E) (p : Path E x y) (ne : x ≠ y) :
    inReach E x < inReach E y := by
  have xy := (pathBound h p).1
  have nx : ¬ Path E y x := by
    intro r
    have := (pathBound h r).1
    exact ne (T.bij.1 _ _ (by omega))
  unfold inReach
  apply strictCount _ _ _ x
  · simp
  · simp [ne,(spec h).mpr p]
  · intro u e
    simp [spec h] at e ⊢
    exact ⟨fun eq => nx (eq ▸ e.2), e.2.trans p⟩

theorem resolved (h : sound T E) (r : isResolved E x = true) (y : Fin n) :
    Path E x y ∨ Path E y x := by
  by_cases e : x = y
  · subst y; exact Or.inl (.refl _)
  apply Classical.byContradiction
  intro bad
  let p := fun u => u != x && (reaches E u x || reaches E x u)
  have lt := strictCount p (fun u => u != x) (by simp [p]; grind) y
    (by apply Bool.eq_false_iff.mpr; simp [p,spec h]; grind) (by simp [Ne.symm e])
  have lt2 := strictCount (fun u => u != x) (fun _ => true) (by simp) x (by simp) rfl
  have le : ((List.finRange n).filter (fun _ => true)).length ≤ n := by simpa using List.length_filter_le (fun _ => true) (List.finRange n)
  have z : ((List.finRange n).filter p).length = n-1 := by
    exact of_decide_eq_true (by simpa [isResolved,p] using r)
  omega

def picked (E : Edges n) (k : Nat) :=
  ((sortBy (key E) (List.finRange n)).filter fun v => !(isResolved E v)).take k

theorem insertSpec (E : Edges n) (x : Fin n) (l : List (Fin n))
    (s : l.Pairwise (fun a b => inReach E a ≤ inReach E b)) :
    (insertBy (key E) x l).Pairwise (fun a b => inReach E a ≤ inReach E b) ∧
    ∀ z, z ∈ insertBy (key E) x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons y l ih =>
    rw [List.pairwise_cons] at s
    specialize ih s.2
    rw [insertBy]
    split
    · rename_i c
      have xy : inReach E x ≤ inReach E y := by simp [key,lexLt] at c; grind
      simp only [List.pairwise_cons,List.mem_cons]
      grind
    · rename_i c
      have yx : inReach E y ≤ inReach E x := by simp [key,lexLt] at c; grind
      simp only [List.pairwise_cons,List.mem_cons]
      grind

theorem sorted (E : Edges n) (l : List (Fin n)) :
    (sortBy (key E) l).Pairwise (fun a b => inReach E a ≤ inReach E b) ∧
    ∀ z, z ∈ sortBy (key E) l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortBy]
  | cons x l ih =>
    rw [sortBy]
    obtain ⟨h,u⟩ := insertSpec E x _ ih.1
    exact ⟨h,fun z => by rw [u,ih.2,List.mem_cons]⟩

theorem earlier (h : sound T E) (k : Nat) (p : Path E x y) (m : y ∈ picked E k) :
    x ∈ picked E k ∨ isResolved E x = true := by
  by_cases e : x = y
  · exact Or.inl (e.symm ▸ m)
  by_cases r : isResolved E x = true
  · exact Or.inr r
  left
  let f := fun v => !(isResolved E v)
  let l := (sortBy (key E) (List.finRange n)).filter f
  obtain ⟨s,mem⟩ := sorted E (List.finRange n)
  have t : l.Pairwise (fun a b => inReach E a ≤ inReach E b) := s.filter f
  have b : x ∈ l := List.mem_filter.mpr ⟨(mem x).mpr (List.mem_finRange _),by simp [f,r]⟩
  rw [← List.take_append_drop k l] at t b
  rcases List.mem_append.mp b with b|b
  · exact b
  have := (List.pairwise_append.mp t).2.2 y m x b
  have := priority h p e
  omega

theorem outcome (Q : List (Fin n)) :
    (x,y) ∈ queryOutcome T Q ↔ x ∈ Q ∧ y ∈ Q ∧ T.rank x < T.rank y := by
  simp [queryOutcome,List.mem_filterMap]
  grind

def comparable (E : Edges n) (x y : Fin n) := Path E x y ∨ Path E y x
def forest (E : Edges n) :=
  ∀ x y z, Path E x z → Path E y z → comparable E x y

theorem preserve (h : sound T E) (k : Nat) : sound T (step T k E) := by
  intro a b e
  rcases List.mem_append.mp e with e|e
  · exact h _ _ e
  exact (outcome _).mp e |>.2.2

theorem selectedPair (k : Nat) (a : x ∈ picked E k) (b : y ∈ picked E k) :
    comparable (step T k E) x y := by
  have ins : ∀ u v, u ∈ picked E k → v ∈ picked E k → T.rank u < T.rank v →
      Path (step T k E) u v := by
    intro u v i j lt
    exact .cons (List.mem_append.mpr (Or.inr ((outcome _).mpr ⟨i,j,lt⟩))) (.refl _)
  by_cases f : T.rank x < T.rank y
  · exact Or.inl (ins x y a b f)
  by_cases g : T.rank y < T.rank x
  · exact Or.inr (ins y x b a g)
  have e := T.bij.1 x y (by omega)
  subst y; exact Or.inl (.refl _)

theorem liftPath (T : TransitiveTournament n) (k : Nat) (p : Path E x y) :
    Path (step T k E) x y :=
  p.mono (fun _ m => List.mem_append.mpr (Or.inl m))

theorem shape (k : Nat) (p : Path (step T k E) x z) :
    Path E x z ∨ ∃ a b, a ∈ picked E k ∧ b ∈ picked E k ∧ Path E x a ∧
      Path (step T k E) x b ∧ Path E b z := by
  induction p with
  | refl => exact Or.inl (.refl _)
  | @cons x y z e p ih =>
    rcases List.mem_append.mp e with old|new
    · rcases ih with u|⟨a,b,i,j,r,s,t⟩
      · exact Or.inl (.cons old u)
      exact Or.inr ⟨a,b,i,j,.cons old r,.cons e s,t⟩
    · obtain ⟨i,j,_⟩ := (outcome _).mp new
      rcases ih with u|⟨a,b,_,l,_,s,t⟩
      · exact Or.inr ⟨x,y,i,j,.refl _,.cons e (.refl _),u⟩
      exact Or.inr ⟨x,b,i,l,.refl _,.cons e s,t⟩

theorem mixed (h : sound T E) (f : forest E) (k : Nat)
    (p : Path (step T k E) x z) (q : Path E y z) :
    comparable (step T k E) x y := by
  have res {a b : Fin n} (r : isResolved E a = true) : comparable (step T k E) a b :=
    (resolved h r b).imp (liftPath T k) (liftPath T k)
  rcases shape k p with u|⟨a,b,i,j,r,s,t⟩
  · exact (f _ _ _ u q).imp (liftPath T k) (liftPath T k)
  rcases earlier h k r i with u|u
  · rcases f _ _ _ q t with v|v
    · rcases earlier h k v j with w|w
      · exact selectedPair k u w
      · exact Or.symm (res w)
    · exact Or.inl (s.trans (liftPath T k v))
  exact res u

theorem invariant (h : sound T E) (f : forest E) (k : Nat) : forest (step T k E) := by
  intro a b c p q
  rcases shape k p with u|⟨i,_,w,_,r,_,_⟩
  · exact Or.symm (mixed h f k q u)
  rcases shape k q with v|⟨j,_,l,_,s,_,_⟩
  · exact mixed h f k p v
  rcases earlier h k r w with x|x
  · rcases earlier h k s l with y|y
    · exact selectedPair k x y
    exact Or.symm ((resolved h y a).imp (liftPath T k) (liftPath T k))
  exact (resolved h x b).imp (liftPath T k) (liftPath T k)

def run (T : TransitiveTournament n) (k : Nat) : Nat → Edges n
  | 0 => []
  | t+1 => step T k (run T k t)

theorem allRounds (T : TransitiveTournament n) (k t : Nat) :
    sound T (run T k t) ∧ forest (run T k t) := by
  induction t with
  | zero =>
    have empty {a b : Fin n} (p : Path [] a b) : a = b := by
      cases p with
      | refl => rfl
      | cons e _ => simp at e
    constructor
    · simp [run,sound]
    · intro a b c u v
      have := empty u
      have := empty v
      subst a; subst b; exact Or.inl (.refl _)
  | succ t ih => exact ⟨preserve ih.1 k,invariant ih.1 ih.2 k⟩

theorem booleanForest (T : TransitiveTournament n) (k t : Nat) (x y z : Fin n)
    (a : reaches (run T k t) x z = true) (b : reaches (run T k t) y z = true) :
    reaches (run T k t) x y = true ∨ reaches (run T k t) y x = true := by
  obtain ⟨h,f⟩ := allRounds T k t
  simp only [spec h] at *
  exact f x y z a b

theorem ancestorResolved (T : TransitiveTournament n) (k t : Nat) (x y z : Fin n)
    (a : reaches (run T k t) x y = true) (b : isResolved (run T k t) y = true) :
    reaches (run T k t) x z = true ∨ reaches (run T k t) z x = true := by
  obtain ⟨h,f⟩ := allRounds T k t
  simp only [spec h] at a ⊢
  rcases resolved h b z with u|u
  · exact Or.inl (a.trans u)
  exact f x z y a u


def order (E : Edges n) := sortBy (key E) (List.finRange n)
def count (E : Edges n) := ((List.finRange n).filter (isResolved E)).length

theorem resolveOf (h : sound T E) (c : ∀ y, comparable E x y) :
    isResolved E x = true := by
  have eq : (fun u => u != x && (reaches E u x || reaches E x u)) = (fun u => u != x) := by
    funext u
    rcases c u with a|a <;> simp [(spec h).mpr a]
  unfold isResolved
  rw [eq,← (List.nodup_finRange n).erase_eq_filter, List.length_erase_of_mem (List.mem_finRange x)]
  simp

theorem prefixClosed (h : sound T E) (f : forest E) (le : inReach E x ≤ inReach E y)
    (r : isResolved E y = true) : isResolved E x = true := by
  have p : Path E x y := by
    rcases resolved h r x with a|a
    · by_cases e : y = x
      · subst x; exact .refl _
      have := priority h a e
      omega
    exact a
  apply resolveOf h
  intro z
  rcases resolved h r z with a|a
  · exact Or.inl (p.trans a)
  exact f x z y p a

theorem permOrder (E : Edges n) : (order E).Perm (List.finRange n) := by
  have ins (x : Fin n) (l : List (Fin n)) : (insertBy (key E) x l).Perm (x::l) := by
    induction l with
    | nil => exact .refl _
    | cons y l ih =>
      rw [insertBy]
      split
      · exact .refl _
      · exact (ih.cons y).trans (.swap x y l)
  unfold order
  generalize List.finRange n = l
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact (ins x _).trans (ih.cons x)

theorem threshold (h : sound T E) (f : forest E) (m : Nat) (le : m ≤ n) :
    stops m E = true ↔ m ≤ count E := by
  let l := order E
  have len : l.length = n := (permOrder E).length_eq.trans List.length_finRange
  have size : (l.take m).length = m := by rw [List.length_take,len]; omega
  have ord : l.Pairwise (fun x y => inReach E x ≤ inReach E y) := (sorted E _).1
  have eq : (l.filter (isResolved E)).length = count E := ((permOrder E).filter _).length_eq
  rw [← List.take_append_drop m l,List.filter_append,List.length_append] at eq
  rw [← List.take_append_drop m l,List.pairwise_append] at ord
  change (l.take m).all (isResolved E) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro a
    rw [List.filter_eq_self.mpr a] at eq
    omega
  · intro a x hx
    by_cases r : isResolved E x = true
    · exact r
    have z : (l.drop m).filter (isResolved E) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy ry => r (prefixClosed h f (ord.2.2 x hx y hy) ry))
    rw [z,List.length_nil] at eq
    have b := List.length_filter_le (isResolved E) (l.take m)
    exact List.length_filter_eq_length_iff.mp (by omega : ((l.take m).filter (isResolved E)).length = (l.take m).length) x hx

theorem correctAt (h : sound T E) (f : forest E) (i : Nat)
    (hi : i < (order E).length) (r : isResolved E (order E)[i] = true) :
    (T.rank (order E)[i]).val = i := by
  let l := order E
  have len : l.length = n := (permOrder E).length_eq.trans List.length_finRange
  have ord : l.Pairwise (fun a b => inReach E a ≤ inReach E b) := (sorted E _).1
  have nd : l.Pairwise (· ≠ ·) := (permOrder E).nodup_iff.mpr (List.nodup_finRange n)
  have lt (a b : Nat) (ha : a < l.length) (hb : b < l.length) (ab : a < b)
      (res : isResolved E l[a] = true) : (T.rank l[a]).val < (T.rank l[b]).val := by
    have ne := List.pairwise_iff_getElem.mp nd a b ha hb ab
    have le := List.pairwise_iff_getElem.mp ord a b ha hb ab
    rcases resolved h res l[b] with p|p
    · have := (pathBound h p).1
      have e : T.rank l[a] ≠ T.rank l[b] := fun e => ne (T.bij.1 _ _ e)
      omega
    · have := priority h p (Ne.symm ne)
      omega
  change i < l.length at hi
  change isResolved E l[i] = true at r
  change (T.rank l[i]).val = i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have prev (j : Nat) (hj : j < i) : (T.rank (l.get ⟨j,by omega⟩)).val = j := by
      exact ih j hj (by omega) (prefixClosed h f
        (List.pairwise_iff_getElem.mp ord j i (by omega) hi hj) r)
    have low : i ≤ (T.rank l[i]).val := by
      by_cases e : (T.rank l[i]).val < i
      · have eq := prev _ e
        have ne := List.pairwise_iff_getElem.mp nd _ i (by omega) hi e
        exact (ne (T.bij.1 _ _ (Fin.ext eq))).elim
      omega
    obtain ⟨y,hy⟩ := T.bij.2 ⟨i,by omega⟩
    obtain ⟨j,hj,v⟩ := List.getElem_of_mem ((permOrder E).mem_iff.mpr (List.mem_finRange y))
    have eq : (T.rank l[j]).val = i := by rw [show l[j] = y from v,hy]
    change j < l.length at hj
    by_cases a : j < i
    · exact (Nat.ne_of_lt a ((prev j a).symm.trans eq)).elim
    by_cases b : i < j
    · have := lt i j hi hj b r; omega
    have : j = i := by omega
    subst j; exact eq

theorem outputCorrect (T : TransitiveTournament n) (k t m : Nat)
    (done : stops m (run T k t) = true)
    (i : Nat) (hi : i < ((order (run T k t)).take m).length) :
    (T.rank ((order (run T k t)).take m)[i]).val = i := by
  obtain ⟨h,f⟩ := allRounds T k t
  have r := List.all_eq_true.mp done _ (List.getElem_mem hi)
  rw [List.getElem_take] at r ⊢
  exact correctAt h f i _ r

theorem lastBatch (h : sound T E) (k : Nat) (few : n ≤ count E + k) :
    ∀ m, stops m (step T k E) = true := by
  let l := order E
  let u := fun x => !(isResolved E x)
  have part (a : List (Fin n)) :
      (a.filter (isResolved E)).length + (a.filter u).length = a.length := by
    induction a with
    | nil => rfl
    | cons x xs ih =>
      unfold u at *
      cases eq : isResolved E x <;> simp [eq] <;> omega
  have e : (l.filter (isResolved E)).length = count E := ((permOrder E).filter _).length_eq
  have len : l.length = n := (permOrder E).length_eq.trans List.length_finRange
  have stepAll (x : Fin n) (a : ¬ isResolved E x = true) : x ∈ picked E k := by
    change x ∈ (l.filter u).take k
    have := part l
    rw [List.take_of_length_le (by omega)]
    exact List.mem_filter.mpr ⟨(permOrder E).mem_iff.mpr (List.mem_finRange x),by simp [u,a]⟩
  intro m
  apply List.all_eq_true.mpr
  intro x _
  apply resolveOf (preserve h k)
  intro y
  by_cases a : isResolved E x = true
  · exact (resolved h a y).imp (liftPath T k) (liftPath T k)
  by_cases b : isResolved E y = true
  · exact Or.symm ((resolved h b x).imp (liftPath T k) (liftPath T k))
  exact selectedPair k (stepAll x a) (stepAll y b)

theorem persistent (h : sound T E) (k : Nat) : count E ≤ count (step T k E) := by
  unfold count
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro x _ r
  apply resolveOf (preserve h k)
  intro y
  exact (resolved h r y).imp (liftPath T k) (liftPath T k)

-- An unresolved root has only resolved strict predecessors.
def root (E : Edges n) (x : Fin n) :=
  isResolved E x ≠ true ∧ ∀ y, y ≠ x → Path E y x → isResolved E y = true

theorem minimum (P : Fin n → Prop) (a : Fin n) (pa : P a) (E : Edges n) :
    ∃ x, P x ∧ ∀ y, P y → inReach E x ≤ inReach E y := by
  classical
  suffices ∀ d b, P b → inReach E b ≤ d →
      ∃ x, P x ∧ ∀ y, P y → inReach E x ≤ inReach E y from
    this _ a pa (Nat.le_refl _)
  intro d
  induction d with
  | zero => intro b p le; exact ⟨b,p,fun _ _ => by omega⟩
  | succ d ih =>
    intro b p le
    by_cases m : ∀ y, P y → inReach E b ≤ inReach E y
    · exact ⟨b,p,m⟩
    apply Classical.byContradiction
    intro bad
    exact m (fun y py => Nat.le_of_not_gt (fun lt => bad (ih y py (by omega))))

theorem twoRoots (h : sound T E) (u : isResolved E x ≠ true) :
    ∃ a b, root E a ∧ root E b ∧ ¬ comparable E a b := by
  classical
  obtain ⟨a,ua,ma⟩ := minimum (fun y => isResolved E y ≠ true) x u E
  have ra : root E a := by
    refine ⟨ua,?_⟩
    intro y ne p
    apply Classical.byContradiction
    intro r
    exact Nat.not_lt_of_ge (ma y r) (priority h p ne)
  have missing : ∃ y, ¬ comparable E a y := by
    apply Classical.byContradiction
    intro bad
    exact ua (resolveOf h (fun y => Classical.byContradiction (fun c => bad ⟨y,c⟩)))
  obtain ⟨z,hz⟩ := missing
  obtain ⟨b,nb,mb⟩ := minimum (fun y => ¬ comparable E a y) z hz E
  refine ⟨a,b,ra,⟨fun r => nb (Or.symm (resolved h r a)),?_⟩,nb⟩
  intro y ne p
  have c : comparable E a y := Classical.byContradiction
    (fun n => Nat.not_lt_of_ge (mb y n) (priority h p ne))
  rcases c with q|q
  · exact (nb (Or.inl (q.trans p))).elim
  exact ra.2 y (fun e => nb (Or.inl (e ▸ p))) q

theorem choice (k : Nat) (px : x ∈ picked E k) (uy : isResolved E y ≠ true)
    (ny : y ∉ picked E k) : inReach E x ≤ inReach E y := by
  let l := (order E).filter fun a => !(isResolved E a)
  have o : l.Pairwise (fun a b => inReach E a ≤ inReach E b) :=
    (sorted E _).1.filter _
  have m : y ∈ l := List.mem_filter.mpr
    ⟨(permOrder E).mem_iff.mpr (List.mem_finRange _),by simp [uy]⟩
  rw [← List.take_append_drop k l] at o m
  exact (List.pairwise_append.mp o).2.2 x px y ((List.mem_append.mp m).resolve_left ny)

theorem rootCap (h : sound T E) (k : Nat) (r : root (step T k E) y) :
    inReach E y ≤ count (step T k E) := by
  unfold inReach count
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro a _ e
  simp [spec h] at e
  exact r.2 a e.1 (liftPath T k e.2)

theorem advance (h : sound T E) (k : Nat) (p : x ∈ picked E k) :
    inReach E x ≤ count (step T k E) := by
  classical
  by_cases all : ∀ y, isResolved (step T k E) y = true
  · unfold count
    rw [List.filter_eq_self.mpr (fun y _ => all y)]
    exact List.length_filter_le _ _
  have ex : ∃ y, isResolved (step T k E) y ≠ true := by
    apply Classical.byContradiction
    intro bad
    exact all (fun y => Classical.byContradiction (fun c => bad ⟨y,c⟩))
  obtain ⟨y,u⟩ := ex
  obtain ⟨a,b,ra,rb,inc⟩ := twoRoots (preserve h k) u
  have aux (z : Fin n) (r : root (step T k E) z) (nz : z ∉ picked E k) :
      inReach E x ≤ count (step T k E) := by
    have uz : isResolved E z ≠ true := fun e => r.1 (resolveOf (preserve h k)
      (fun w => (resolved h e w).imp (liftPath T k) (liftPath T k)))
    exact Nat.le_trans (choice k p uz nz) (rootCap h k r)
  by_cases aQ : a ∈ picked E k
  · exact aux b rb (fun bQ => inc (selectedPair k aQ bQ))
  exact aux a ra aQ

theorem selectedOpen (k : Nat) (p : x ∈ picked E k) : isResolved E x ≠ true := by
  have e := (List.mem_filter.mp (List.mem_of_mem_take p)).2
  simpa using e

theorem resolvedFirst (h : sound T E) (f : forest E) (u : isResolved E x ≠ true)
    (r : isResolved E y = true) : y ≠ x ∧ Path E y x := by
  have ne : y ≠ x := fun e => u (e ▸ r)
  rcases resolved h r x with p|p
  · exact ⟨ne,p⟩
  exact (u (prefixClosed h f (Nat.le_of_lt (priority h p (Ne.symm ne))) r)).elim

def localRank (T : TransitiveTournament n) (E : Edges n) (k : Nat) (x : Fin n) :=
  ((List.finRange n).filter fun u => decide (u ∈ picked E k) && decide (T.rank u < T.rank x)).length

theorem combine (l : List (Fin n)) (p q r : Fin n → Bool)
    (a : ∀ u, p u = true → r u = true)
    (b : ∀ u, q u = true → r u = true)
    (d : ∀ u, q u = true → p u ≠ true) :
    (l.filter p).length + (l.filter q).length ≤ (l.filter r).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    specialize a x
    specialize b x
    specialize d x
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp_all <;> omega

theorem gain (h : sound T E) (f : forest E) (k : Nat) (p : x ∈ picked E k) :
    count E + localRank T E k x ≤ inReach (step T k E) x := by
  unfold count localRank inReach
  apply combine
  · intro u r
    obtain ⟨ne,z⟩ := resolvedFirst h f (selectedOpen k p) r
    simp [ne,(spec (preserve h k)).mpr (liftPath T k z)]
  · intro u r
    simp at r
    have ne : u ≠ x := fun e => by subst u; have := r.2; omega
    have z : Path (step T k E) u x :=
      .cons (List.mem_append.mpr (Or.inr ((outcome _).mpr ⟨r.1,p,r.2⟩))) (.refl _)
    simp [ne,(spec (preserve h k)).mpr z]
  · intro u r
    simp at r
    exact selectedOpen k r.1

theorem growing (h : sound T E) (k : Nat) : inReach E x ≤ inReach (step T k E) x := by
  unfold inReach
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro a _ u
  simp [spec h,spec (preserve h k)] at u ⊢
  exact ⟨u.1,liftPath T k u.2⟩

theorem revisit (T : TransitiveTournament n) (k i j : Nat) (lt : i < j)
    (a : x ∈ picked (run T k i) k) (b : x ∈ picked (run T k j) k) :
    count (run T k i) + localRank T (run T k i) k x ≤ count (run T k (j+1)) := by
  have mono : ∀ d, i < d → inReach (run T k (i+1)) x ≤ inReach (run T k d) x := by
    intro d
    induction d with
    | zero => omega
    | succ d ih =>
      intro e
      by_cases z : i = d
      · subst d; exact Nat.le_refl _
      exact Nat.le_trans (ih (by omega)) (growing (allRounds T k d).1 k)
  obtain ⟨h,f⟩ := allRounds T k i
  exact Nat.le_trans (gain h f k a) (Nat.le_trans (mono j lt) (advance (allRounds T k j).1 k b))

theorem stopNext (T : TransitiveTournament n) (k t m : Nat) (le : m ≤ n)
    (a : x ∈ picked (run T k t) k) (enough : m ≤ inReach (run T k t) x) :
    stops m (run T k (t+1)) = true := by
  obtain ⟨h,f⟩ := allRounds T k (t+1)
  exact (threshold h f m le).mpr (Nat.le_trans enough (advance (allRounds T k t).1 k a))

#print axioms advance
#print axioms gain
#print axioms revisit
#print axioms stopNext
end Forest
namespace BlitzLedger
structure Visit where
  before : Nat
  after : Nat
  rank : Nat

-- The previous query gives a persistent prefix of known predecessors.
def valid (k m : Nat) : List Visit → Prop
  | [] => True
  | [x] => x.rank < k ∧ x.before ≤ x.after ∧ x.after < m
  | x::y::l => x.rank < k ∧ x.before ≤ x.after ∧ x.after < m ∧
      x.before + x.rank ≤ y.after ∧ valid k m (y::l)

def advance (x : Visit) := x.after - x.before

theorem telescope (k m : Nat) (x : Visit) (xs : List Visit)
    (h : valid k m (x::xs)) :
    x.before + ((x::xs).map Visit.rank).sum ≤
      (m-1) + (k-1) + (xs.map advance).sum := by
  induction xs generalizing x with
  | nil =>
    simp [valid] at h
    simp
    omega
  | cons y l ih =>
    rw [valid] at h
    specialize ih y h.2.2.2.2
    simp only [List.map_cons,List.sum_cons,advance] at ih ⊢
    omega
end BlitzLedger
namespace Forest
variable {n : Nat}

theorem rankLt (T : TransitiveTournament n) (E : Edges n) (k : Nat) (x : Fin n)
    (a : x ∈ picked E k) : localRank T E k x < k := by
  let p := fun u => decide (u ∈ picked E k)
  have b : ((List.finRange n).filter p).length ≤ k := by
    rw [← ((permOrder E).filter p).length_eq]
    let l := (order E).filter fun v => !(isResolved E v)
    have e : (order E).filter p = l.filter p := by
      unfold l
      rw [List.filter_filter]
      apply List.filter_congr
      intro y _
      by_cases h : y ∈ picked E k
      · simp [p,h,selectedOpen k h]
      · simp [p,h]
    have nd : l.Nodup := ((permOrder E).nodup_iff.mpr (List.nodup_finRange n)).filter _
    have w := List.take_append_drop k l
    rw [← w,List.nodup_append] at nd
    have z : (l.drop k).filter p = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy m
      exact nd.2.2 y (of_decide_eq_true m) y hy rfl
    rw [e,← w,List.filter_append,z,List.append_nil]
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
  unfold localRank
  exact Nat.lt_of_lt_of_le (strictCount _ p (by simp [p]; grind) x (by simp) (by simp [p,a])) b

def record (T : TransitiveTournament n) (k : Nat) (x : Fin n) (i : Nat) : BlitzLedger.Visit :=
  ⟨count (run T k i), count (run T k (i+1)), localRank T (run T k i) k x⟩

theorem history (T : TransitiveTournament n) (k m : Nat) (x : Fin n) (times : List Nat)
    (le : m ≤ n) (inc : times.Pairwise (· < ·))
    (vis : ∀ i ∈ times, x ∈ picked (run T k i) k ∧ stops m (run T k (i+1)) ≠ true) :
    BlitzLedger.valid k m (times.map (record T k x)) := by
  induction times with
  | nil => exact True.intro
  | cons i l ih =>
    obtain ⟨a,b⟩ := vis i (by simp)
    have r := rankLt T _ k x a
    have w : count (run T k i) ≤ count (run T k (i+1)) := persistent (allRounds T k i).1 k
    obtain ⟨s,f⟩ := allRounds T k (i+1)
    have h := Nat.lt_of_not_ge (fun g => b ((threshold s f m le).mpr g))
    rw [List.pairwise_cons] at inc
    specialize ih inc.2 (fun j hj => vis j (by simp [hj]))
    cases l with
    | nil => exact ⟨r,w,h⟩
    | cons j l =>
      exact ⟨r,w,h,revisit T k i j (inc.1 j (by simp)) a (vis j (by simp)).1,ih⟩
#print axioms history
end Forest
