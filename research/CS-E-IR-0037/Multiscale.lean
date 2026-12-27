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
namespace BlitzLedger

theorem account (k m : Nat) (ls : List (List Visit))
    (h : ∀ l ∈ ls, valid k m l) :
    (ls.flatten.map Visit.rank).sum ≤
      ls.length * ((m-1)+(k-1)) + (ls.flatten.map advance).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    specialize ih (fun a ha => h a (by simp [ha]))
    have step : (l.map Visit.rank).sum ≤ (m-1)+(k-1)+(l.map advance).sum := by
      cases l with
      | nil => simp
      | cons x xs =>
        have z := telescope k m x xs (h _ (by simp))
        simp only [List.map_cons,List.sum_cons] at z ⊢
        omega
    simp only [List.flatten_cons,List.map_append,List.sum_append,List.length_cons,Nat.succ_mul]
    omega

theorem triangle (k : Nat) : 2*(List.range k).sum = k*(k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.sum_append]
    cases k <;> simp [Nat.succ_mul,Nat.mul_succ] at ih ⊢ <;> omega

theorem ps {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p <;> simp_all <;> omega

theorem cs (l : List Visit) (n : Nat) : (l.map (fun _ => n)).sum = l.length*n := by
  induction l <;> simp_all [Nat.succ_mul] <;> omega

def batch (k : Nat) (p : Nat) (l : List Visit) :=
  (l.map Visit.rank).Perm (List.range k) ∧ ∀ x ∈ l, advance x = p

theorem batches (k : Nat) (qs : List (Nat × List Visit))
    (h : ∀ q ∈ qs, batch k q.1 q.2) :
    2*((qs.flatMap Prod.snd).map Visit.rank).sum = qs.length*(k*(k-1)) ∧
    ((qs.flatMap Prod.snd).map advance).sum = k*(qs.map Prod.fst).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    specialize ih (fun a ha => h a (by simp [ha]))
    obtain ⟨perm,hp⟩ := h q (by simp)
    have len := perm.length_eq
    simp at len
    have e : (q.2.map advance).sum = k*q.1 := by
      have a : q.2.map advance = q.2.map (fun _ => q.1) :=
        List.map_congr_left hp
      rw [a]
      rw [cs,len]
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,
      List.map_cons,List.sum_cons,ps perm,e,Nat.succ_mul,Nat.mul_add]
    have tr := triangle k
    omega

theorem budget (k m n : Nat) (ls : List (List Visit)) (qs : List (Nat × List Visit))
    (len : ls.length = n) (h : ∀ l ∈ ls, valid k m l)
    (b : ∀ q ∈ qs, batch k q.1 q.2)
    (same : ls.flatten.Perm (qs.flatMap Prod.snd))
    (stop : (qs.map Prod.fst).sum ≤ m-1) :
    qs.length*(k*(k-1)) ≤ 2*(n*((m-1)+(k-1)) + k*(m-1)) := by
  have a := account k m ls h
  obtain ⟨x,y⟩ := batches k qs b
  rw [len,ps (same.map Visit.rank),ps (same.map advance),y] at a
  have := Nat.mul_le_mul_left k stop
  omega

theorem small (k m n q : Nat) (hk : 2 ≤ k) (hm : m ≤ k) (hn : k ≤ n)
    (b : q*(k*(k-1)) ≤ 2*(n*((m-1)+(k-1)) + k*(m-1))) :
    (q+1)*k ≤ 7*n := by
  have a := Nat.mul_le_mul_left n (show m-1 ≤ k-1 by omega)
  have c := Nat.mul_le_mul hn (show m-1 ≤ k-1 by omega)
  rw [Nat.mul_add n,← Nat.mul_assoc q] at b
  have e : q*k ≤ 6*n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k-1 by omega)
    rw [Nat.mul_assoc 6]
    omega
  rw [Nat.succ_mul]
  omega
end BlitzLedger
namespace Forest
variable {n : Nat}
/-- The procedure stops within `budget` rounds. -/
def stopsWithin {n : Nat} (T : TransitiveTournament n) (k m : Nat) : Nat → List (Fin n × Fin n) → Bool
  | 0, E => stops m E
  | budget + 1, E => if stops m E then true else stopsWithin T k m budget (step T k E)

theorem full (T : TransitiveTournament n) (k m : Nat) (E : Edges n)
    (s : sound T E) (more : stops m (step T k E) ≠ true) :
    ((List.finRange n).filter (fun u => decide (u ∈ picked E k))).length = k := by
  have many : count E + k < n := Nat.lt_of_not_ge (fun h => more (lastBatch s k h m))
  have part (l : List (Fin n)) :
      (l.filter (isResolved E)).length + (l.filter fun v => !(isResolved E v)).length = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases e : isResolved E x <;> simp [e] <;> omega
  have cnt : ((order E).filter (isResolved E)).length = count E := ((permOrder E).filter _).length_eq
  have len : (order E).length = n := (permOrder E).length_eq.trans List.length_finRange
  have parts := part (order E)
  let p := fun u => decide (u ∈ picked E k)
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
  have u : (l.take k).filter p = l.take k := List.filter_eq_self.mpr
    (fun x hx => decide_eq_true (show x ∈ picked E k from hx))
  rw [u,List.length_take]
  unfold l
  omega

theorem permOfLength {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (len : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    obtain ⟨hx,h⟩ := List.nodup_cons.mp nd
    have mem := sub (show x ∈ x::xs by simp)
    have z : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    have e := List.length_erase_of_mem mem
    simp only [List.length_cons] at len
    exact ((ih h z (by omega)).cons x).trans (List.perm_cons_erase mem).symm

theorem ranks (T : TransitiveTournament n) (k m : Nat) (E : Edges n)
    (s : sound T E) (more : stops m (step T k E) ≠ true) :
    (((List.finRange n).filter fun u => decide (u ∈ picked E k)).map
      (localRank T E k)).Perm (List.range k) := by
  have lt (x y : Fin n) (hx : x ∈ picked E k) (h : T.rank x < T.rank y) :
      localRank T E k x < localRank T E k y := by
    unfold localRank
    apply strictCount _ _ _ x
    · simp
    · simp [hx,h]
    · intro u; simp; intro a b; exact ⟨a,by omega⟩
  apply permOfLength
  · have aux (l : List (Fin n)) (nd : l.Nodup) (ok : ∀ x ∈ l, x ∈ picked E k) :
        (l.map (localRank T E k)).Nodup := by
      induction l with
      | nil => simp
      | cons x l ih =>
        obtain ⟨hx,nd⟩ := List.nodup_cons.mp nd
        simp only [List.forall_mem_cons] at ok
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih nd ok.2⟩
        intro e
        obtain ⟨y,hy,ey⟩ := List.mem_map.mp e
        have a := lt x y ok.1
        have b := lt y x (ok.2 y hy)
        exact hx ((T.bij.1 y x (by omega)) ▸ hy)
    exact aux _ ((List.nodup_finRange n).filter _) (by simp)
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (rankLt T E k x (of_decide_eq_true (List.mem_filter.mp hx).2))
  · rw [List.length_map,List.length_range,full T k m E s more]

open BlitzLedger
theorem transpose {α β γ : Type} (xs : List α) (ys : List β) (g : α → β → List γ) :
    (xs.flatMap fun x => ys.flatMap (g x)).Perm
      (ys.flatMap fun y => xs.flatMap fun x => g x y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    refine ((List.Perm.refl _).append ih).trans ?_
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.flatMap_cons,List.append_assoc]
      apply List.Perm.append_left
      refine List.Perm.trans ?_ (ih.append_left _)
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _

theorem cells {α β : Type} (xs : List α) (p : α → Bool) (g : α → β) :
    xs.flatMap (fun x => if p x then [g x] else []) = (xs.filter p).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih]
    cases e : p x <;> simp [e]

def inc (T : TransitiveTournament n) (k i : Nat) :=
  count (run T k (i+1)) - count (run T k i)

theorem totalInc (T : TransitiveTournament n) (k q : Nat) :
    ((List.range q).map (inc T k)).sum + count (run T k 0) = count (run T k q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : count (run T k q) ≤ count (run T k (q+1)) := persistent (allRounds T k q).1 k
    rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,inc]
    omega

theorem queryBudget (T : TransitiveTournament n) (k m q : Nat) (le : m ≤ n)
    (more : ∀ i, i ≤ q → stops m (run T k i) ≠ true) :
    q*(k*(k-1)) ≤ 2*(n*((m-1)+(k-1))+k*(m-1)) := by
  let xs := List.finRange n
  let ys := List.range q
  let p := fun (x : Fin n) (i : Nat) => decide (x ∈ picked (run T k i) k)
  let g := fun (x : Fin n) (i : Nat) => if p x i then [record T k x i] else []
  let ls := xs.map fun x => ys.flatMap (g x)
  let qs := ys.map fun i => (inc T k i, xs.flatMap fun x => g x i)
  have same : ls.flatten.Perm (qs.flatMap Prod.snd) := by
    simpa only [ls,qs,List.flatMap_map,← List.flatMap_def,Function.comp_def] using transpose xs ys g
  have h : ∀ l ∈ ls, valid k m l := by
    intro l hl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
    unfold g
    rw [cells]
    apply history _ _ _ _ _ le (List.pairwise_lt_range.filter _)
    intro i hi
    obtain ⟨u,v⟩ := List.mem_filter.mp hi
    exact ⟨of_decide_eq_true v,more (i+1) (List.mem_range.mp u)⟩
  have b : ∀ z ∈ qs, batch k z.1 z.2 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have e := more (i+1) (List.mem_range.mp hi)
    have w : xs.flatMap (fun x => g x i) =
        (xs.filter fun x => p x i).map (fun x => record T k x i) :=
      cells xs (fun x => p x i) (fun x => record T k x i)
    simp only [w,batch,List.map_map]
    constructor
    · exact ranks T k m _ (allRounds T k i).1 e
    · intro v hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      rfl
  have stop : (qs.map Prod.fst).sum ≤ m-1 := by
    have u := totalInc T k q
    obtain ⟨s,f⟩ := allRounds T k q
    have w := Nat.lt_of_not_ge (fun z => more q (Nat.le_refl _) ((threshold s f m le).mpr z))
    change ((ys.map _).map Prod.fst).sum ≤ m-1
    rw [List.map_map]
    change ((List.range q).map (inc T k)).sum ≤ m-1
    omega
  have z := budget k m n ls qs (by simp [ls,xs]) h b same stop
  simpa only [qs,ys,List.length_map,List.length_range] using z

theorem noStop (T : TransitiveTournament n) (k m q j : Nat)
    (fail : stopsWithin T k m q (run T k j) ≠ true) :
    ∀ i, j ≤ i → i ≤ j+q → stops m (run T k i) ≠ true := by
  induction q generalizing j with
  | zero =>
    intro i lo hi
    have : i = j := by omega
    subst i
    exact fail
  | succ q ih =>
    rw [stopsWithin] at fail
    split at fail
    · contradiction
    · rename_i ne
      intro i lo hi
      by_cases z : i = j
      · subst i; exact ne
      exact ih (j+1) fail i (by omega) (by omega)

theorem finiteBound (T : TransitiveTournament n) (k m q : Nat) (le : m ≤ n)
    (large : 2*(n*((m-1)+(k-1))+k*(m-1)) < q*(k*(k-1))) :
    stopsWithin T k m q [] = true := by
  apply Classical.byContradiction
  intro fail
  have a := noStop T k m q 0 fail
  exact Nat.not_lt_of_ge (queryBudget T k m q le
    (fun i hi => a i (Nat.zero_le _) (by omega))) large

theorem topAtMostWidth (T : TransitiveTournament n) (k m : Nat)
    (hk : 2 ≤ k) (hm : m ≤ k) (hn : k ≤ n) :
    stopsWithin T k m (7*n/k) [] = true := by
  apply Classical.byContradiction
  intro fail
  have a := noStop T k m (7*n/k) 0 fail
  have b := queryBudget T k m (7*n/k) (by omega)
    (fun i hi => a i (Nat.zero_le _) (by omega))
  have e := BlitzLedger.small k m n _ hk hm hn b
  have z := (Nat.le_div_iff_mul_le (show 0 < k by omega)).mpr e
  omega

#print axioms ranks
#print axioms queryBudget
#print axioms finiteBound
#print axioms topAtMostWidth
end Forest
namespace Growth

-- Visits store sizes of inclusive descendant sets.
structure Visit where
  old : Nat
  new : Nat

def fast (a : Nat) (v : Visit) := decide (a*v.old ≤ v.new)
def F (a : Nat) (vs : List Visit) := (vs.filter (fast a)).length
def S (a : Nat) (vs : List Visit) := (vs.filter (fun v => !(fast a v))).length

def chain (n : Nat) : List Visit → Prop
  | [] => True
  | [v] => v.old ≤ v.new ∧ v.new ≤ n
  | v::w::vs => v.old ≤ v.new ∧ v.new ≤ w.old ∧ chain n (w::vs)

theorem gains (a n : Nat) (v : Visit) (vs : List Visit) (g : chain n (v::vs)) :
    a ^ F a (v::vs) * v.old ≤ n := by
  induction vs generalizing v with
  | nil =>
    simp only [chain] at g
    by_cases f : a*v.old ≤ v.new <;> simp [F,fast,f] <;> omega
  | cons w vs ih =>
    rw [chain] at g
    specialize ih w g.2.2
    have step := Nat.le_trans (Nat.mul_le_mul_left (a ^ F a (w::vs)) g.2.1) ih
    by_cases f : a*v.old ≤ v.new
    · have e : F a (v::w::vs) = F a (w::vs)+1 := by
        simp only [F,List.filter_cons,fast,decide_eq_true_eq,f,ite_true,List.length_cons]
      rw [e,Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ f) step
    · have e : F a (v::w::vs) = F a (w::vs) := by
        simp only [F,List.filter_cons,fast,decide_eq_true_eq,f,ite_false]
      rw [e]
      exact Nat.le_trans (Nat.mul_le_mul_left _ g.1) step

theorem lifetime (a n l : Nat) (ha : 1 < a) (cap : n < a^l)
    (vs : List Visit) (g : chain n vs) (pos : ∀ v ∈ vs, 0 < v.old) :
    F a vs ≤ l := by
  cases vs with
  | nil => simp [F]
  | cons v vs =>
    have h := gains a n v vs g
    have u := pos v (by simp)
    have e := Nat.mul_le_mul_left (a ^ F a (v::vs)) (show 1 ≤ v.old by omega)
    rw [Nat.mul_one] at e
    by_cases b : F a (v::vs) ≤ l
    · exact b
    have := Nat.pow_le_pow_right (show 0 < a by omega) (show l ≤ F a (v::vs) by omega)
    omega

theorem aggregate (p : Visit → Bool) (ls : List (List Visit)) (b : Nat)
    (ok : ∀ l ∈ ls, (l.filter p).length ≤ b) :
    (ls.flatten.filter p).length ≤ ls.length*b := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have z := ok l (by simp)
    specialize ih (fun t h => ok t (by simp [h]))
    simp only [List.flatten_cons,List.filter_append,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem splitCount (a : Nat) (vs : List Visit) : F a vs + S a vs = vs.length := by
  induction vs with
  | nil => simp [F,S]
  | cons v vs ih =>
    cases e : fast a v <;> simp [F,S,e] at ih ⊢ <;> omega

structure Subtree where
  prior : List Nat
  post : List Nat

def visit (t : Subtree) : Visit := ⟨t.prior.length,t.post.length⟩

theorem inclusion (xs ys : List Nat) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,h⟩ := List.nodup_cons.mp nd
    have mem := sub (show x ∈ x::xs by simp)
    have z : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    specialize ih _ h z
    rw [List.length_erase_of_mem mem] at ih
    have : 0 < ys.length := by cases ys <;> simp_all
    simp; omega

def covers : List Subtree → Prop
  | [] => True
  | x::xs => (x::xs).flatMap Subtree.prior ⊆ x.post ∧ covers xs


def weight (ts : List Subtree) := (ts.flatMap Subtree.prior).length
def slow (a : Nat) (ts : List Subtree) := S a (ts.map visit)

theorem line (a t : Nat) (ts : List Subtree)
    (nd : (ts.flatMap Subtree.prior).Nodup) (cov : covers ts) :
    2^t * slow a ts ≤ a * weight ts + 2^t * (a*t) := by
  induction t generalizing ts with
  | zero =>
    induction ts with
    | nil => simp [slow,S]
    | cons x xs ih =>
      rw [covers] at cov
      have le := inclusion _ _ nd cov.1
      rw [List.flatMap_cons,List.nodup_append] at nd
      specialize ih nd.2.1 cov.2
      simp only [slow,S,List.map_cons,List.filter_cons,weight,List.flatMap_cons,
        List.length_append,Nat.mul_add] at ih ⊢
      split
      · rename_i bad
        simp [fast,visit] at bad
        simp only [List.flatMap_cons,List.length_append] at le
        rw [List.length_cons]
        grind
      · omega
  | succ t prev =>
    induction ts with
    | nil => simp [slow,S]
    | cons x xs ih =>
      have old := prev _ nd cov
      rw [covers] at cov
      have le := inclusion _ _ nd cov.1
      rw [List.flatMap_cons,List.nodup_append] at nd
      specialize ih nd.2.1 cov.2
      by_cases low : weight (x::xs) ≤ 2^(t+1)
      · have z := Nat.mul_le_mul_left a low
        rw [Nat.pow_succ] at z ⊢
        grind
      · simp only [slow,S,List.map_cons,List.filter_cons,weight,List.flatMap_cons,
          List.length_append,Nat.mul_add] at ih ⊢
        split
        · rename_i bad
          simp [fast,visit] at bad
          change ¬ (weight (x::xs) ≤ _) at low
          change weight (x::xs) ≤ _ at le
          rw [List.length_cons,Nat.mul_succ,Nat.pow_succ]
          rw [Nat.pow_succ] at ih
          grind
        · omega

theorem depthBound (a t : Nat) (ts : List Subtree)
    (nd : (ts.flatMap Subtree.prior).Nodup) (cov : covers ts)
    (cap : weight ts ≤ 2^t) : slow a ts ≤ a*(t+1) := by
  have e := line a t ts nd cov
  have h := Nat.mul_le_mul_left a cap
  have p : 0 < 2^t := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_left _ p
  grind


open Forest
variable {n : Nat}
def below (E : Edges n) (x : Fin n) :=
  ((List.finRange n).filter (reaches E x)).map Fin.val
def tree (T : TransitiveTournament n) (k : Nat) (E : Edges n) (x : Fin n) : Subtree :=
  ⟨below E x,below (step T k E) x⟩

theorem member {E : Edges n} {x : Fin n} {j : Nat} {T : TransitiveTournament n}
    (h : sound T E) :
    j ∈ below E x ↔ ∃ y, Path E x y ∧ y.val = j := by
  simp [below,spec h]

theorem distinct (E : Edges n) (x : Fin n) : (below E x).Nodup := by
  unfold below List.Nodup
  rw [List.pairwise_map]
  exact ((List.nodup_finRange n).filter _).imp (fun h e => h (Fin.ext e))

theorem separate (T : TransitiveTournament n) (k : Nat) (E : Edges n)
    (s : sound T E) (f : forest E) (d : Nat) (xs : List (Fin n))
    (nd : xs.Nodup) (depth : ∀ x ∈ xs, inReach E x = d) :
    ((xs.map (tree T k E)).flatMap Subtree.prior).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.flatMap_cons,List.nodup_append]
    refine ⟨distinct E x,ih nd.2 (fun y hy => depth y (by simp [hy])),?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    obtain ⟨v,p,rfl⟩ := (member s (x := x)).mp ha
    obtain ⟨w,q,e⟩ := (member s (x := y)).mp hv
    have : w = v := Fin.ext e
    subst w
    have xy : x ≠ y := fun e => nd.1 (e.symm ▸ hy)
    have := depth x (by simp)
    have := depth y (by simp [hy])
    rcases f _ _ _ p q with a|a
    · have := priority s a xy; omega
    · have := priority s a (Ne.symm xy); omega

theorem nested (T : TransitiveTournament n) (k : Nat) (E : Edges n)
    (s : sound T E) (xs : List (Fin n))
    (ord : xs.Pairwise fun x y => T.rank x < T.rank y)
    (sel : ∀ x ∈ xs, x ∈ picked E k) :
    covers (xs.map (tree T k E)) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [List.pairwise_cons] at ord
    rw [List.forall_mem_cons] at sel
    rw [List.map_cons,covers]
    refine ⟨?_,ih ord.2 sel.2⟩
    intro j hj
    obtain ⟨t,ht,hj⟩ := List.mem_flatMap.mp hj
    rw [← List.map_cons] at ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    obtain ⟨v,p,rfl⟩ := (member s (x := y)).mp hj
    apply (member (preserve s k) (x := x)).mpr
    refine ⟨v,?_,rfl⟩
    rcases List.mem_cons.mp hy with e|e
    · subst y; exact liftPath T k p
    exact .cons (List.mem_append.mpr (Or.inr ((outcome _).mpr
      ⟨sel.1,sel.2 y e,ord.1 y e⟩))) (liftPath T k p)

theorem arrange (T : TransitiveTournament n) (xs : List (Fin n)) (nd : xs.Nodup) :
    ∃ ys, xs.Perm ys ∧ ys.Pairwise fun x y => T.rank x < T.rank y := by
  have ins (x : Fin n) (l : List (Fin n)) (ne : x ∉ l)
      (s : l.Pairwise fun u v => T.rank u < T.rank v) :
      ∃ ys, (x::l).Perm ys ∧ ys.Pairwise fun u v => T.rank u < T.rank v := by
    induction l with
    | nil => exact ⟨[x],.refl _,by simp⟩
    | cons y l ih =>
      obtain ⟨h,tl⟩ := List.pairwise_cons.mp s
      by_cases lt : T.rank x < T.rank y
      · refine ⟨_,.refl _,List.pairwise_cons.mpr ⟨?_,s⟩⟩
        intro z hz
        rcases List.mem_cons.mp hz with e|e
        · subst z; exact lt
        have := h z e
        omega
      have neq : T.rank x ≠ T.rank y := fun e => ne (by simp [T.bij.1 _ _ e])
      obtain ⟨zs,p,g⟩ := ih (fun a => ne (by simp [a])) tl
      refine ⟨y::zs,(List.Perm.swap y x l).trans (p.cons y),List.pairwise_cons.mpr ⟨?_,g⟩⟩
      intro z hz
      rcases List.mem_cons.mp (p.mem_iff.mpr hz) with e|e
      · subst z; omega
      exact h z e
  induction xs with
  | nil => exact ⟨[],.refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    obtain ⟨l,p,o⟩ := ih d
    obtain ⟨ys,w,g⟩ := ins x l (fun e => ne (p.mem_iff.mpr e)) o
    exact ⟨ys,(p.cons x).trans w,g⟩

def measure (T : TransitiveTournament n) (k : Nat) (E : Edges n) (x : Fin n) :=
  visit (tree T k E x)

theorem oneDepth (T : TransitiveTournament n) (k t a d : Nat) (cap : n ≤ 2^t)
    (E : Edges n) (s : sound T E) (f : forest E)
    (xs : List (Fin n)) (nd : xs.Nodup)
    (sel : ∀ x ∈ xs, x ∈ picked E k) (dep : ∀ x ∈ xs, inReach E x = d) :
    S a (xs.map (measure T k E)) ≤ a*(t+1) := by
  obtain ⟨ys,p,o⟩ := arrange T xs nd
  have q := separate T k E s f d ys (p.nodup_iff.mp nd)
    (fun y hy => dep y (p.mem_iff.mpr hy))
  have w := nested T k E s ys o (fun y hy => sel y (p.mem_iff.mpr hy))
  have b : weight (ys.map (tree T k E)) ≤ 2^t := by
    apply Nat.le_trans _ cap
    have sub : ((ys.map (tree T k E)).flatMap Subtree.prior) ⊆ List.range n := by
      intro j hj
      obtain ⟨u,hu,hj⟩ := List.mem_flatMap.mp hj
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨v,_,rfl⟩ := (member s (x := y)).mp hj
      exact List.mem_range.mpr v.isLt
    simpa [weight] using inclusion _ _ q sub
  have h := depthBound a t _ q w b
  unfold slow at h
  rw [List.map_map] at h
  exact Nat.le_trans (Nat.le_of_eq ((p.map (measure T k E)).filter _).length_eq) h

theorem layers (T : TransitiveTournament n) (k t a : Nat) (cap : n ≤ 2^t)
    (E : Edges n) (s : sound T E) (f : forest E)
    (d h : Nat) (xs : List (Fin n)) (nd : xs.Nodup)
    (sel : ∀ x ∈ xs, x ∈ picked E k)
    (dep : ∀ x ∈ xs, d ≤ inReach E x ∧ inReach E x < d+h) :
    S a (xs.map (measure T k E)) ≤ h*(a*(t+1)) := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [S]
    | cons x xs => have := dep x (by simp); omega
  | succ h ih =>
    let p := fun x => decide (inReach E x = d+h)
    have u := oneDepth T k t a (d+h) cap E s f (xs.filter p) (nd.filter _)
      (fun x hx => sel x (List.mem_filter.mp hx).1)
      (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    have v := ih (xs.filter fun x => !p x) (nd.filter _)
      (fun x hx => sel x (List.mem_filter.mp hx).1) (by
        intro x hx
        obtain ⟨g,e⟩ := List.mem_filter.mp hx
        have := dep x g
        simp [p] at e
        omega)
    have z := (((List.filter_append_perm p xs).map (measure T k E)).filter
      (fun v => !(fast a v))).length_eq
    rw [List.map_append,List.filter_append,List.length_append] at z
    unfold S at *
    rw [Nat.succ_mul]
    omega

def participants (E : Edges n) (k : Nat) :=
  (List.finRange n).filter fun x => decide (x ∈ picked E k)

theorem roundSlow (T : TransitiveTournament n) (k t a i : Nat) (cap : n ≤ 2^t) :
    S a ((participants (run T k i) k).map (measure T k (run T k i))) ≤
      (inc T k i + 1)*(a*(t+1)) := by
  obtain ⟨s,f⟩ := allRounds T k i
  apply layers T k t a cap _ s f (count (run T k i)) _ _ ((List.nodup_finRange n).filter _)
  · simp
  intro x hx
  have p : x ∈ picked (run T k i) k := of_decide_eq_true (List.mem_filter.mp hx).2
  have hi := advance s k p
  have lo : count (run T k i) ≤ inReach (run T k i) x := by
    unfold count inReach
    rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro y _ r
    obtain ⟨ne,g⟩ := resolvedFirst s f (selectedOpen k p) r
    simp [ne,(spec s).mpr g]
  unfold inc
  rw [run]
  omega

def atTime (T : TransitiveTournament n) (k : Nat) (x : Fin n) (i : Nat) :=
  measure T k (run T k i) x

theorem life (T : TransitiveTournament n) (k : Nat) (x : Fin n) (is : List Nat)
    (o : is.Pairwise (· < ·)) :
    chain n (is.map (atTime T k x)) ∧ ∀ v ∈ is.map (atTime T k x), 0 < v.old := by
  have len (i : Nat) : 0 < (below (run T k i) x).length ∧ (below (run T k i) x).length ≤ n := by
    constructor
    · have hx : x.val ∈ below (run T k i) x :=
        (member (allRounds T k i).1).mpr ⟨x,.refl _,rfl⟩
      exact List.length_pos_of_mem hx
    · unfold below
      rw [List.length_map]
      simpa using List.length_filter_le (reaches (run T k i) x) (List.finRange n)
  have one (i : Nat) : (below (run T k i) x).length ≤ (below (run T k (i+1)) x).length := by
    apply inclusion _ _ (distinct _ _)
    intro j hj
    obtain ⟨y,p,rfl⟩ := (member (allRounds T k i).1).mp hj
    exact (member (allRounds T k (i+1)).1).mpr ⟨y,liftPath T k p,rfl⟩
  have mono (i j : Nat) (le : i ≤ j) : (below (run T k i) x).length ≤ (below (run T k j) x).length := by
    induction j with
    | zero => have : i = 0 := by omega
              subst i; exact Nat.le_refl _
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact Nat.le_refl _
      exact Nat.le_trans (ih (by omega)) (one j)
  constructor
  · induction is with
    | nil => exact True.intro
    | cons i l ih =>
      rw [List.pairwise_cons] at o
      specialize ih o.2
      cases l with
      | nil => exact ⟨one i,(len (i+1)).2⟩
      | cons j l => exact ⟨one i,mono (i+1) j (o.1 j (by simp)),ih⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact (len i).1

def rounds (T : TransitiveTournament n) (k q : Nat) :=
  (List.range q).flatMap fun i => (participants (run T k i) k).map (measure T k (run T k i))

theorem fastTotal (T : TransitiveTournament n) (k q a l : Nat) (ha : 1 < a) (cap : n < a^l) :
    F a (rounds T k q) ≤ n*l := by
  let p := fun x i => decide (x ∈ picked (run T k i) k)
  let g := fun x i => if p x i then [atTime T k x i] else []
  let rows := (List.finRange n).map fun x => (List.range q).flatMap (g x)
  have f : F a rows.flatten ≤ rows.length*l := by
    apply aggregate
    intro vs hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    unfold g
    rw [cells]
    obtain ⟨u,v⟩ := life T k x _ (List.pairwise_lt_range.filter (p x))
    exact lifetime a n l ha cap _ u v
  have perm : rows.flatten.Perm (rounds T k q) := by
    have eq : (fun i => (List.finRange n).flatMap fun x => g x i) =
        (fun i => (participants (run T k i) k).map (measure T k (run T k i))) := by
      funext i
      exact cells _ (fun x => p x i) (measure T k (run T k i))
    have z := transpose (List.finRange n) (List.range q) g
    rw [eq] at z
    simpa only [rows,← List.flatMap_def,rounds] using z
  have e : F a rows.flatten = F a (rounds T k q) := (perm.filter _).length_eq
  rw [e] at f
  simpa only [rows,List.length_map,List.length_finRange] using f

theorem sumRounds (T : TransitiveTournament n) (k m q a t : Nat) (cap : n ≤ 2^t)
    (more : ∀ i, i ≤ q → stops m (run T k i) ≠ true) :
    (rounds T k q).length = q*k ∧
    S a (rounds T k q) ≤ (((List.range q).map (inc T k)).sum + q)*(a*(t+1)) := by
  induction q with
  | zero => simp [rounds,S]
  | succ q ih =>
    obtain ⟨u,v⟩ := ih (fun i hi => more i (by omega))
    have len : (participants (run T k q) k).length = k :=
      full T k m _ (allRounds T k q).1 (more (q+1) (by omega))
    have w := roundSlow T k t a q cap
    have eq : rounds T k (q+1) = rounds T k q ++
        (participants (run T k q) k).map (measure T k (run T k q)) := by
      simp [rounds,List.range_succ]
    rw [eq,List.length_append,List.length_map,len,u,Nat.succ_mul]
    refine ⟨rfl,?_⟩
    unfold S at v w ⊢
    rw [List.filter_append,List.length_append,List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind

theorem growthBudget (T : TransitiveTournament n) (k m q a l t : Nat) (le : m ≤ n)
    (ha : 1 < a) (cap : n < a^l) (bin : n ≤ 2^t)
    (more : ∀ i, i ≤ q → stops m (run T k i) ≠ true) :
    q*k ≤ n*l + (m+q)*(a*(t+1)) := by
  have u := fastTotal T k q a l ha cap
  obtain ⟨len,v⟩ := sumRounds T k m q a t bin more
  have c := splitCount a (rounds T k q)
  have z := totalInc T k q
  obtain ⟨s,f⟩ := allRounds T k q
  have w := Nat.lt_of_not_ge (fun e => more q (Nat.le_refl _) ((threshold s f m le).mpr e))
  have := Nat.mul_le_mul_right (a*(t+1)) (show ((List.range q).map (inc T k)).sum + q ≤ m+q by omega)
  omega

theorem beyondWidth (T : TransitiveTournament n) (k m a l t : Nat) (le : m ≤ n)
    (kn : k ≤ n) (ha : 1 < a) (cap : n < a^l) (bin : n ≤ 2^t)
    (room : 2*(a*(t+1)) ≤ k) (top : m*(a*(t+1)) ≤ n*l) :
    stopsWithin T k m (n*(4*l+1)/k) [] = true := by
  apply Classical.byContradiction
  intro fail
  let q := n*(4*l+1)/k
  have h := noStop T k m q 0 fail
  have b := growthBudget T k m q a l t le ha cap bin
    (fun i hi => h i (Nat.zero_le _) (by omega))
  have x := Nat.mul_le_mul_left q room
  have y : (q+1)*k ≤ n*(4*l+1) := by grind
  have pos : 0 < k := by
    have := Nat.mul_le_mul_left a (show 1 ≤ t+1 by omega)
    rw [Nat.mul_one] at this
    omega
  have z : q+1 ≤ q := (Nat.le_div_iff_mul_le pos).mpr y
  omega
#print axioms roundSlow
#print axioms fastTotal
#print axioms growthBudget
#print axioms beyondWidth
end Growth

namespace Growth
open Forest
-- k = b^4, n = b^8, m ≤ b^6 for powers of two b ≥ 4.
theorem family (s b n k m : Nat) (T : TransitiveTournament n) (hs : 2 ≤ s)
    (hb : b = 2^s) (hn : n = b^8) (hk : k = b^4) (hm : m ≤ b^6) :
    stopsWithin T k m (37 * k) [] = true := by
  have linear : ∀ j : Nat, 8*j+1 ≤ 9*2^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      have := Nat.pow_pos (n := j) (by decide : 0 < 2)
      rw [Nat.pow_succ]
      omega
  have b4 : 4 ≤ b := by
    rw [hb]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have bin : n ≤ 2^(8*s) := by rw [hn,hb,Nat.mul_comm 8,Nat.pow_mul]; exact Nat.le_refl _
  have cap : n < b^9 := by
    rw [hn,show b^9 = b^8*b from Nat.pow_succ b 8]
    have p : 0 < b^8 := Nat.pow_pos (by omega)
    exact Nat.lt_of_lt_of_le (show b^8 < b^8*4 by omega) (Nat.mul_le_mul_left _ b4)
  have size := linear s
  rw [← hb] at size
  have room : 2*(b*(8*s+1)) ≤ k := by
    have h := Nat.mul_le_mul_left b size
    by_cases e : s = 2
    · rw [hk,hb,e]; decide
    have v : 18 ≤ b^2 := by
      have big : 2^3 ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.pow_le_pow_left (show 8 ≤ b by omega) 2
      omega
    rw [hk,show b^4 = b^2*b^2 from Nat.pow_add b 2 2]
    have := Nat.mul_le_mul_left (b^2) v
    grind
  have top : m*(b*(8*s+1)) ≤ n*9 := by
    rw [hn]
    have := Nat.mul_le_mul hm (Nat.mul_le_mul_left b size)
    grind
  have le : m ≤ n := by
    rw [hn]
    exact Nat.le_trans hm (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 8))
  have kn : k ≤ n := by
    rw [hn,hk]
    exact Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 8)
  have eq : n*(4*9+1)/k = 37*k := by
    have p : 0 < k := by rw [hk]; exact Nat.pow_pos (by omega)
    have square : n = k*k := by rw [hk,hn,← Nat.pow_add]
    rw [square,show k*k*(4*9+1) = 37*k*k by grind,Nat.mul_div_cancel _ p]
  rw [← eq]
  exact beyondWidth T k m b 9 (8*s) le kn (by omega) cap bin room top
#print axioms family
end Growth

namespace Growth
open Forest
-- Deal with small widths directly from the visit ledger.
theorem narrow (n k m : Nat) (T : TransitiveTournament n) (hk : 2 ≤ k)
    (kn : k ≤ n) (mn : m ≤ n) (short : m - 1 ≤ 17*(k-1)) :
    stopsWithin T k m (n*49/k) [] = true := by
  apply Classical.byContradiction
  intro fail
  let q := n*49/k
  have a := noStop T k m q 0 fail
  have b := queryBudget T k m q mn (fun i hi => a i (Nat.zero_le _) (by omega))
  have u := Nat.mul_le_mul_left n short
  have v := Nat.mul_le_mul_left k mn
  have w := Nat.mul_le_mul_right n (show k ≤ 2*(k-1) by omega)
  have r : q*k ≤ 40*n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k-1 by omega)
    have e := Nat.mul_le_mul_left k (show m-1 ≤ m by omega)
    simp only [Nat.mul_add,Nat.mul_left_comm n 17] at b u
    rw [← Nat.mul_assoc q] at b
    rw [Nat.mul_assoc 40]
    rw [Nat.mul_assoc 2,Nat.mul_comm (k-1) n] at w
    omega
  have z : q+1 ≤ q := (Nat.le_div_iff_mul_le (show 0 < k by omega)).mpr (by
    rw [Nat.succ_mul]; omega)
  omega

theorem squareRatio (k n m r : Nat) (cap : n ≤ k^2) (pos : 0 < k)
    (top : m^2*k ≤ n^2) (kr : k ≤ r^2) : m ≤ r*k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ pos
  have le := Nat.pow_le_pow_left cap 2
  have h := Nat.mul_le_mul_right (k^2*k) kr
  rw [Nat.mul_pow]
  grind

theorem tiny (n k m : Nat) (hk : 2 ≤ k) (small : k < 256)
    (cap : n ≤ k^2) (top : m^2*k ≤ n^2) : m-1 ≤ 17*(k-1) := by
  by_cases h : k < 16
  · have := squareRatio k n m 4 cap (by omega) top (by omega)
    omega
  have := squareRatio k n m 16 cap (by omega) top (by omega)
  omega

theorem logRoom (s : Nat) (hs : 2 ≤ s) :
    8*(s+1)+1 ≤ 7*2^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases e : s = 1
    · subst s; decide
    specialize ih (by omega)
    rw [Nat.pow_succ]
    omega

theorem allWidths (n k m : Nat) (T : TransitiveTournament n) (hk : 2 ≤ k)
    (kn : k ≤ n) (cap : n ≤ k^2) (top : m^2*k ≤ n^2) :
    stopsWithin T k m (n*49/k) [] = true := by
  have mn : m ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have := Nat.mul_le_mul_left (m^2) (show 1 ≤ k by omega)
    rw [Nat.mul_one] at this
    omega
  by_cases small : k < 256
  · exact narrow n k m T hk kn mn (tiny n k m hk small cap top)
  let s := k.log2/4
  let b := 2^s
  have log8 : 8 ≤ k.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hs : 2 ≤ s := by unfold s; omega
  have b4 : 4 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have lo : b^4 ≤ k := by
    unfold b
    rw [← Nat.pow_mul]
    exact (Nat.le_log2 (by omega)).mp (Nat.div_mul_le_self _ _)
  have hi : k < 2^(4*(s+1)) := (Nat.log2_lt (by omega)).mp (by unfold s; omega)
  have bin : n ≤ 2^(8*(s+1)) := by
    have h := Nat.pow_le_pow_left (Nat.le_of_lt hi) 2
    rw [← Nat.pow_mul,show 4*(s+1)*2 = 8*(s+1) by omega] at h
    exact Nat.le_trans cap h
  have bound : n < b^12 := by
    have h := Nat.pow_lt_pow_left hi (by decide : 2 ≠ 0)
    rw [← Nat.pow_mul] at h
    unfold b
    rw [← Nat.pow_mul]
    apply Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt cap h)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have lin : 8*(s+1)+1 ≤ 7*b := logRoom s hs
  have room : 2*(b*(8*(s+1)+1)) ≤ k := by
    have h := Nat.mul_le_mul_left b lin
    have sq := Nat.pow_le_pow_left b4 2
    have v := Nat.mul_le_mul_left (b^2) (show 14 ≤ b^2 by omega)
    rw [show b^4 = b^2*b^2 from Nat.pow_add b 2 2] at lo
    grind
  have enough : m*(b*(8*(s+1)+1)) ≤ n*12 := by
    have sq : m*b^2 ≤ n := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [Nat.mul_pow,← Nat.pow_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ lo) top
    have := Nat.mul_le_mul_left m (Nat.mul_le_mul_left b lin)
    grind
  exact beyondWidth T k m b 12 (8*(s+1)) mn kn (by omega) bound bin room enough
#print axioms allWidths
end Growth

namespace Growth
open Forest

theorem powerRegime (c d : Nat) (hc : 0 < c) (hd : 0 < d) :
    ∃ C : Nat, 0 < C ∧ ∀ (n k m : Nat), 2 ≤ k → k ≤ n → n ≤ k^c → m^d*k ≤ n^d →
      ∃ q : Nat, q*k ≤ C*n ∧ ∀ T : TransitiveTournament n, stopsWithin T k m q [] = true := by
  let w := 4*d
  let A := w*c
  let B := (2^(w*(2*A+2)))^c
  have wp : 0 < w := by unfold w; omega
  have ap : 0 < A := Nat.mul_pos wp hc
  refine ⟨max (4*B^2+1) (4*(2*A)+1),by omega,?_⟩
  intro n k m hk kn cap top
  have mn : m ≤ n := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hd)).mp
    have := Nat.mul_le_mul_left (m^d) (show 1 ≤ k by omega)
    rw [Nat.mul_one] at this
    omega
  let s := k.log2/w
  by_cases small : s < 2*A+2
  · have bound : n ≤ B := by
      apply Nat.le_trans cap
      apply Nat.pow_le_pow_left
      apply Nat.le_of_lt
      apply (Nat.log2_lt (by omega)).mp
      rw [Nat.mul_comm w]
      exact (Nat.div_lt_iff_lt_mul wp).mp small
    refine ⟨4*B^2+1,Nat.mul_le_mul (by omega) kn,fun T => finiteBound T k m _ mn ?_⟩
    have a := Nat.mul_le_mul bound (show (m-1)+(k-1) ≤ 2*B by omega)
    have b := Nat.mul_le_mul (show k ≤ B by omega) (show m-1 ≤ B by omega)
    have e : 2 ≤ k*(k-1) := Nat.mul_le_mul hk (show 1 ≤ k-1 by omega)
    have z := Nat.mul_le_mul_left (4*B^2+1) e
    grind
  have hs : 1 ≤ s := by omega
  let b := 2^s
  have grow : ∀ i : Nat, i+1 ≤ 2^i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  have lin : s+1 ≤ b := grow s
  have bp : 1 < b := by omega
  have lo : b^w ≤ k := by
    unfold b
    rw [← Nat.pow_mul]
    exact (Nat.le_log2 (by omega)).mp (Nat.div_mul_le_self _ _)
  have hi : k < 2^(w*(s+1)) := by
    apply (Nat.log2_lt (by omega)).mp
    rw [Nat.mul_comm w]
    exact (Nat.div_lt_iff_lt_mul wp).mp (Nat.lt_succ_self s)
  let t := A*(s+1)
  have bin : n < 2^t := by
    have h := Nat.pow_lt_pow_left hi (Nat.ne_of_gt hc)
    rw [← Nat.pow_mul,show w*(s+1)*c = t by unfold t A; grind] at h
    exact Nat.lt_of_le_of_lt cap h
  have large : n < b^(2*A) := by
    unfold b
    rw [← Nat.pow_mul]
    have e := Nat.mul_le_mul_left A (show s+1 ≤ 2*s by omega)
    apply Nat.lt_of_lt_of_le bin
    apply Nat.pow_le_pow_right (by decide)
    unfold t
    grind
  have coeff : t+1 ≤ (A+1)*b := by
    have := Nat.mul_le_mul_left A lin
    unfold t
    grind
  have room : 2*(b*(t+1)) ≤ k := by
    have r : 2*(t+1) ≤ b*b := by
      have := Nat.mul_le_mul_right b (show 2*(A+1) ≤ b by omega)
      grind
    have v := Nat.mul_le_mul_left b r
    have h : b^3 ≤ b^w := Nat.pow_le_pow_right (by omega) (by unfold w; omega)
    grind
  have enough : m*(b*(t+1)) ≤ n*(2*A) := by
    have sq : m*b^4 ≤ n := by
      apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hd)).mp
      rw [Nat.mul_pow,← Nat.pow_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ lo) top
    have u := Nat.mul_le_mul_left m (Nat.mul_le_mul_left b coeff)
    have e := Nat.mul_le_mul_left m (Nat.pow_le_pow_right (show 0 < b by omega) (show 2 ≤ 4 by decide))
    have z := Nat.mul_le_mul (show m*b^2 ≤ n by omega) (show A+1 ≤ 2*A by omega)
    grind
  refine ⟨n*(4*(2*A)+1)/k,?_,fun T => beyondWidth T k m b (2*A) t mn kn bp large
    (Nat.le_of_lt bin) room enough⟩
  apply Nat.le_trans (Nat.div_mul_le_self _ _)
  rw [Nat.mul_comm n]
  exact Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
#print axioms powerRegime
end Growth

namespace Growth
open Forest
variable {n : Nat}

theorem variableBudget (T : TransitiveTournament n) (k m a l t : Nat) (le : m ≤ n)
    (ha : 1 < a) (cap : n < a^l) (bin : n ≤ 2^t)
    (room : a*(t+1) < k) :
    stopsWithin T k m ((n*l + m*(a*(t+1))) / (k-a*(t+1)) + 1) [] = true := by
  apply Classical.byContradiction
  intro fail
  let q := (n*l + m*(a*(t+1))) / (k-a*(t+1)) + 1
  have h := noStop T k m q 0 fail
  have b := growthBudget T k m q a l t le ha cap bin
    (fun i hi => h i (Nat.zero_le _) (by omega))
  rw [Nat.add_mul] at b
  have v : q*(k-a*(t+1)) ≤ n*l + m*(a*(t+1)) := by
    rw [Nat.mul_sub]
    grind
  have z := (Nat.le_div_iff_mul_le (show 0 < k-a*(t+1) by omega)).mpr v
  unfold q at z
  omega

theorem fullRanking (T : TransitiveTournament n) (k : Nat) (kn : k ≤ n)
    (room : 2*(n.log2+2) < k) :
    stopsWithin T k n (n*(3*n.log2+5)/(k-2*(n.log2+2))+1) [] = true := by
  have cap : n < 2^(n.log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
  have h := variableBudget T k n 2 (n.log2+1) (n.log2+1)
    (Nat.le_refl _) (by decide) cap (Nat.le_of_lt cap) room
  rw [← Nat.mul_add, show n.log2+1+2*(n.log2+1+1) = 3*n.log2+5 by omega] at h
  exact h
#print axioms variableBudget
#print axioms fullRanking
end Growth

namespace Forest
variable {n : Nat} {E : Edges n} {x y : Fin n} {T : TransitiveTournament n}
def precedes (E : Edges n) (x y : Fin n) :=
  inReach E x < inReach E y ∨ (inReach E x = inReach E y ∧ outReach E x ≤ outReach E y)
theorem lexInsert (E : Edges n) (x : Fin n) (l : List (Fin n))
    (s : l.Pairwise (fun a b => precedes E a b)) :
    (insertBy (key E) x l).Pairwise (fun a b => precedes E a b) ∧
    ∀ z, z ∈ insertBy (key E) x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons y l ih =>
    rw [List.pairwise_cons] at s
    specialize ih s.2
    rw [insertBy]
    split
    · rename_i c
      have xy : precedes E x y := by simp [key,lexLt] at c; unfold precedes; grind
      simp only [List.pairwise_cons,List.mem_cons]
      unfold precedes at *; grind
    · rename_i c
      have yx : precedes E y x := by simp [key,lexLt] at c; unfold precedes; grind
      simp only [List.pairwise_cons,List.mem_cons]
      unfold precedes at *; grind

theorem lexSorted (E : Edges n) (l : List (Fin n)) :
    (sortBy (key E) l).Pairwise (fun a b => precedes E a b) ∧
    ∀ z, z ∈ sortBy (key E) l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortBy]
  | cons x l ih =>
    rw [sortBy]
    obtain ⟨h,u⟩ := lexInsert E x _ ih.1
    exact ⟨h,fun z => by rw [u,ih.2,List.mem_cons]⟩

theorem lexChoice (k : Nat) (px : x ∈ picked E k) (uy : isResolved E y ≠ true)
    (ny : y ∉ picked E k) : precedes E x y := by
  let l := (order E).filter fun a => !(isResolved E a)
  have o : l.Pairwise (fun a b => precedes E a b) :=
    (lexSorted E _).1.filter _
  have m : y ∈ l := List.mem_filter.mpr
    ⟨(permOrder E).mem_iff.mpr (List.mem_finRange _),by simp [uy]⟩
  rw [← List.take_append_drop k l] at o m
  exact (List.pairwise_append.mp o).2.2 x px y ((List.mem_append.mp m).resolve_left ny)

theorem phaseOrder (s : sound T E) (f : forest E) (k : Nat)
    (px : x ∈ picked E k) (uy : isResolved (step T k E) y ≠ true)
    (dy : inReach (step T k E) y ≤ count E) :
    outReach E x ≤ outReach (step T k E) y := by
  have old : isResolved E y ≠ true := by
    intro r
    apply uy
    apply resolveOf (preserve s k)
    exact fun z => (resolved s r z).imp (liftPath T k) (liftPath T k)
  have sub : ∀ u, isResolved E u = true →
      (u != y && reaches (step T k E) u y) = true := by
    intro u r
    obtain ⟨ne,p⟩ := resolvedFirst s f old r
    simp [ne,(spec (preserve s k)).mpr (liftPath T k p)]
  have lo : count E ≤ inReach E x := by
    unfold count inReach
    rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro u _ r
    obtain ⟨ne,g⟩ := resolvedFirst s f (selectedOpen k px) r
    simp [ne,(spec s).mpr g]
  by_cases py : y ∈ picked E k
  · have p : Path (step T k E) y x := by
      rcases selectedPair (T := T) k py px with h|h
      · exact h
      by_cases eq : x = y
      · subst x; exact .refl _
      exact False.elim ((Nat.not_lt.mpr dy) (strictCount _ _ sub x
        (by simp [selectedOpen k px]) (by simp [eq,(spec (preserve s k)).mpr h])))
    unfold outReach
    rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro z _ hz
    simp [spec s,spec (preserve s k)] at hz ⊢
    refine ⟨?_,p.trans (liftPath T k hz.2)⟩
    intro e
    subst z
    have := priority s hz.2 (Ne.symm hz.1)
    have := growing (x := y) s k
    omega
  have c := lexChoice k px old py
  unfold precedes at c
  have := growing (x := y) s k
  apply Nat.le_trans (show outReach E x ≤ outReach E y by omega)
  unfold outReach
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro z _ hz
  simp [spec s,spec (preserve s k)] at hz ⊢
  exact ⟨hz.1,liftPath T k hz.2⟩
#print axioms phaseOrder
end Forest

namespace Forest
variable {n : Nat} {x y : Fin n}
theorem phaseInterval (T : TransitiveTournament n) (k i j : Nat) (lt : i < j)
    (px : x ∈ picked (run T k i) k) (py : y ∈ picked (run T k j) k)
    (flat : count (run T k (j+1)) ≤ count (run T k i)) :
    outReach (run T k i) x ≤ outReach (run T k j) y := by
  have aux : ∀ d, i < d → isResolved (run T k d) y ≠ true →
      inReach (run T k d) y ≤ count (run T k i) →
      outReach (run T k i) x ≤ outReach (run T k d) y := by
    intro d
    induction d with
    | zero => omega
    | succ d ih =>
      intro hd u b
      obtain ⟨s,f⟩ := allRounds T k d
      rw [run] at u b ⊢
      by_cases e : i = d
      · subst d; exact phaseOrder s f k px u b
      have old : isResolved (run T k d) y ≠ true := by
        intro r
        apply u
        apply resolveOf (preserve s k)
        exact fun z => (resolved s r z).imp (liftPath T k) (liftPath T k)
      apply Nat.le_trans (ih (by omega) old (Nat.le_trans (growing s k) b))
      unfold outReach
      rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
      apply List.countP_mono_left
      intro z _ hz
      simp [spec s,spec (preserve s k)] at hz ⊢
      exact ⟨hz.1,liftPath T k hz.2⟩
  exact aux j lt (selectedOpen k py) (Nat.le_trans (advance (allRounds T k j).1 k py) flat)
#print axioms phaseInterval
end Forest

namespace Growth
open Forest
variable {n : Nat} {T : TransitiveTournament n} {E : Edges n} {x y : Fin n}
def size (E : Edges n) (x : Fin n) := (below E x).length
def level (E : Edges n) (x : Fin n) := (size E x).log2

theorem sizeEq (s : sound T E) (x : Fin n) : size E x = outReach E x + 1 := by
  let l := (List.finRange n).filter (reaches E x)
  have mem : x ∈ l := List.mem_filter.mpr ⟨List.mem_finRange _,(spec s).mpr (.refl _)⟩
  have eq : outReach E x = (l.erase x).length := by
    have nd : l.Nodup := (List.nodup_finRange n).filter _
    rw [nd.erase_eq_filter]
    simp [outReach,l,List.filter_filter]
  rw [eq,List.length_erase_of_mem mem]
  have := List.length_pos_of_mem mem
  unfold size below
  rw [List.length_map]
  change l.length = _
  omega

theorem sizeCap (E : Edges n) (x : Fin n) : size E x ≤ n := by
  unfold size below
  rw [List.length_map]
  simpa using List.length_filter_le (reaches E x) (List.finRange n)

theorem rootDepth (s : sound T E) (f : forest E) (k : Nat)
    (flat : count (step T k E) ≤ count E) (p : x ∈ picked E k) :
    inReach E x = count E := by
  apply Nat.le_antisymm (Nat.le_trans (advance s k p) flat)
  unfold count inReach
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro u _ r
  obtain ⟨ne,g⟩ := resolvedFirst s f (selectedOpen k p) r
  simp [ne,(spec s).mpr g]

theorem pairGain (s : sound T E) (f : forest E) (k : Nat)
    (flat : count (step T k E) ≤ count E) (a : x ∈ picked E k) (b : y ∈ picked E k)
    (ne : x ≠ y) (p : Path (step T k E) x y) :
    size E x + size E y ≤ size (step T k E) x := by
  have nd := separate T k E s f (count E) [x,y] (by simp [ne]) (by
    simp [rootDepth s f k flat a,rootDepth s f k flat b])
  change (([tree T k E x,tree T k E y]).flatMap Subtree.prior).Nodup at nd
  simp [tree] at nd
  unfold size
  rw [← List.length_append]
  apply inclusion
  · simpa [List.nodup_append,distinct] using nd
  intro j hj
  apply (member (preserve s k)).mpr
  rcases List.mem_append.mp hj with h|h
  · obtain ⟨v,g,rfl⟩ := (member s).mp h
    exact ⟨v,liftPath T k g,rfl⟩
  obtain ⟨v,g,rfl⟩ := (member s).mp h
  exact ⟨v,p.trans (liftPath T k g),rfl⟩

theorem logMono {a b : Nat} (pos : 0 < a) (h : a ≤ b) : a.log2 ≤ b.log2 :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans ((Nat.le_log2 (by omega)).mp (Nat.le_refl _)) h)

theorem levelStep (s : sound T E) (k : Nat) (x : Fin n) :
    level E x ≤ level (step T k E) x := by
  apply logMono (by rw [sizeEq s]; omega)
  apply inclusion _ _ (distinct _ _)
  intro j hj
  obtain ⟨v,g,rfl⟩ := (member s).mp hj
  exact (member (preserve s k)).mpr ⟨v,liftPath T k g,rfl⟩

theorem promote (s : sound T E) (f : forest E) (k : Nat)
    (flat : count (step T k E) ≤ count E) (a : x ∈ picked E k) (b : y ∈ picked E k)
    (ne : x ≠ y) (p : Path (step T k E) x y) (eq : level E x = level E y) :
    level E x < level (step T k E) x := by
  have gain := pairGain s f k flat a b ne p
  have u : 2^(level E x) ≤ size E x :=
    (Nat.le_log2 (by rw [sizeEq s]; omega)).mp (Nat.le_refl _)
  have v : 2^(level E x) ≤ size E y := by
    rw [eq]; exact (Nat.le_log2 (by rw [sizeEq s]; omega)).mp (Nat.le_refl _)
  apply (Nat.le_log2 (show size (step T k E) x ≠ 0 by rw [sizeEq (preserve s k)]; omega)).mpr
  rw [Nat.pow_succ]
  omega

def mass (E : Edges n) := ((List.finRange n).map (level E)).sum

theorem sumBound (l : List (Fin n)) (g h : Fin n → Nat) (le : ∀ x, g x ≤ h x) :
    (l.map g).sum ≤ (l.map h).sum ∧
    (∀ x ∈ l, g x < h x → (l.map g).sum < (l.map h).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    grind

theorem charge (s : sound T E) (f : forest E) (k m d : Nat) (hk : 2 ≤ k)
    (flat : count (step T k E) ≤ count E) (more : stops m (step T k E) ≠ true)
    (low : ∀ x ∈ picked E k, d ≤ level E x) :
    mass E < mass (step T k E) ∨ ∃ x ∈ picked E k, d < level E x := by
  have len : (participants E k).length = k := full T k m E s more
  have nd : (participants E k).Nodup := (List.nodup_finRange n).filter _
  have sub : ∀ x ∈ participants E k, x ∈ picked E k := by simp [participants]
  generalize participants E k = l at len nd sub
  cases l with
  | nil => simp at len; omega
  | cons x xs =>
    cases xs with
    | nil => simp at len; omega
    | cons y ys =>
      simp only [List.forall_mem_cons] at sub
      have a := sub.1
      have b := sub.2.1
      have ne : x ≠ y := by simp at nd; exact nd.1.1
      by_cases u : d < level E x
      · exact Or.inr ⟨x,a,u⟩
      by_cases v : d < level E y
      · exact Or.inr ⟨y,b,v⟩
      have eq : level E x = level E y := by have := low x a; have := low y b; omega
      left
      have grow := (sumBound (List.finRange n) _ _ (levelStep s k)).2
      rcases selectedPair (T := T) k a b with p|p
      · exact grow x (List.mem_finRange _) (promote s f k flat a b ne p eq)
      exact grow y (List.mem_finRange _) (promote s f k flat b a ne.symm p eq.symm)

theorem levelCap (s : sound T E) (x : Fin n) : level E x ≤ n.log2 :=
  logMono (by rw [sizeEq s]; omega) (sizeCap E x)

theorem ledger (T : TransitiveTournament n) (k m q : Nat) (hk : 2 ≤ k)
    (more : ∀ i, i ≤ q → stops m (run T k i) ≠ true) :
    ∃ d ≤ n.log2, q ≤ mass (run T k q) + count (run T k q)*(n.log2+1) + d ∧
    (count (run T k (q+1)) ≤ count (run T k q) →
      ∀ x ∈ picked (run T k q) k, d ≤ level (run T k q) x) := by
  induction q with
  | zero => exact ⟨0,Nat.zero_le _,Nat.zero_le _,fun _ _ _ => Nat.zero_le _⟩
  | succ q ih =>
    obtain ⟨d,cap,b,low⟩ := ih (fun i hi => more i (by omega))
    obtain ⟨s,f⟩ := allRounds T k q
    have mono : mass (run T k q) ≤ mass (run T k (q+1)) :=
      (sumBound (List.finRange n) _ _ (levelStep s k)).1
    have pc : count (run T k q) ≤ count (run T k (q+1)) := persistent s k
    by_cases flat : count (run T k (q+1)) ≤ count (run T k q)
    · have same := Nat.le_antisymm flat pc
      specialize low flat
      have next (x : Fin n) (p : x ∈ picked (run T k q) k)
          (h : count (run T k (q+2)) ≤ count (run T k (q+1)))
          (y : Fin n) (r : y ∈ picked (run T k (q+1)) k) :
          level (run T k q) x ≤ level (run T k (q+1)) y := by
        have c := phaseInterval T k q (q+1) (by omega) p r (Nat.le_trans h flat)
        apply logMono
        · rw [sizeEq s]; omega
        rw [sizeEq s,sizeEq (allRounds T k (q+1)).1]
        omega
      rcases charge s f k m d hk flat (more (q+1) (by omega)) low with grow|⟨x,p,g⟩
      · change mass (run T k q) < mass (run T k (q+1)) at grow
        refine ⟨d,cap,by rw [same]; omega,?_⟩
        have len := full T k m _ s (more (q+1) (by omega))
        obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_eq (by omega : 0 < k) len.symm)
        have p := of_decide_eq_true (List.mem_filter.mp hx).2
        exact fun h y r => Nat.le_trans (low x p) (next x p h y r)
      exact ⟨d+1,Nat.le_trans g (levelCap s x),by rw [same]; omega,
        fun h y r => Nat.le_trans g (next x p h y r)⟩
    have c := Nat.mul_le_mul_right (n.log2+1)
      (show count (run T k q)+1 ≤ count (run T k (q+1)) by omega)
    rw [Nat.succ_mul] at c
    exact ⟨0,Nat.zero_le _,by omega,fun _ _ _ => Nat.zero_le _⟩

theorem smallWidths (T : TransitiveTournament n) (k m : Nat) (hk : 2 ≤ k) (le : m ≤ n) :
    stopsWithin T k m (n*n.log2 + m*(n.log2+1)) [] = true := by
  apply Classical.byContradiction
  intro fail
  let q := n*n.log2 + m*(n.log2+1)
  have h := noStop T k m q 0 fail
  obtain ⟨d,cap,b,_⟩ := ledger T k m q hk (fun i hi => h i (Nat.zero_le _) (by omega))
  obtain ⟨s,f⟩ := allRounds T k q
  have w := Nat.lt_of_not_ge (fun e => h q (Nat.zero_le _) (by omega) ((threshold s f m le).mpr e))
  have c := Nat.mul_le_mul_right (n.log2+1) w
  rw [Nat.succ_mul] at c
  have u := (sumBound (List.finRange n) _ (fun _ => n.log2) (levelCap s)).1
  have v : mass (run T k q) ≤ n*n.log2 := by
    have eq (l : List (Fin n)) : (l.map (fun _ => n.log2)).sum = l.length*n.log2 := by
      induction l with
      | nil => simp
      | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
    rw [eq,List.length_finRange] at u
    exact u
  unfold q at *
  omega
#print axioms smallWidths
end Growth

namespace Growth
open Forest
variable {n : Nat} {T : TransitiveTournament n} {E : Edges n}

theorem topLevel (E : Edges n) (l : List (Fin n)) (pos : 0 < l.length) :
    ∃ x ∈ l, ∀ y ∈ l, level E y ≤ level E x := by
  induction l with
  | nil => simp at pos
  | cons a l ih =>
    by_cases h : 0 < l.length
    · obtain ⟨x,hx,b⟩ := ih h
      by_cases c : level E a ≤ level E x
      · exact ⟨x,by simp [hx],by simp [c]; exact b⟩
      refine ⟨a,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Nat.le_refl _
      exact Nat.le_trans (b y hy) (by omega)
    have e : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l; exact ⟨a,by simp,by simp⟩

theorem scaledCharge (s : sound T E) (f : forest E) (k m d : Nat) (hk : 2 ≤ k)
    (flat : count (step T k E) ≤ count E) (more : stops m (step T k E) ≠ true)
    (low : ∀ x ∈ picked E k, d ≤ level E x) :
    ∃ x ∈ picked E k, mass E + d + (k-1) ≤ mass (step T k E) + level E x := by
  let l := participants E k
  let stay := fun x => decide (level E x = level (step T k E) x)
  have len : l.length = k := full T k m E s more
  have nd : l.Nodup := (List.nodup_finRange n).filter _
  have sub : ∀ x ∈ l, x ∈ picked E k := by simp [l,participants]
  obtain ⟨z,hz,top⟩ := topLevel E l (by omega)
  refine ⟨z,sub z hz,?_⟩
  let tag := fun x => level E x - d
  have unique (x y : Fin n) (a : x ∈ l.filter stay) (b : y ∈ l.filter stay)
      (ne : x ≠ y) : tag x ≠ tag y := by
    obtain ⟨hx,u⟩ := List.mem_filter.mp a
    obtain ⟨hy,v⟩ := List.mem_filter.mp b
    have px := sub x hx
    have py := sub y hy
    have := low x px
    have := low y py
    simp only [stay,decide_eq_true_eq] at u v
    intro e
    unfold tag at e
    have eq : level E x = level E y := by omega
    rcases selectedPair (T := T) k px py with p|p
    · have := promote s f k flat px py ne p eq; omega
    have := promote s f k flat py px ne.symm p eq.symm; omega
  have nod : ((l.filter stay).map tag).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (nd.filter stay).imp_of_mem (fun a b h => unique _ _ a b h)
  have bound : (l.filter stay).length ≤ level E z - d + 1 := by
    have incl : (l.filter stay).map tag ⊆ List.range (level E z - d + 1) := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
      have := top x (List.mem_filter.mp hx).1
      apply List.mem_range.mpr
      unfold tag; omega
    simpa using inclusion _ _ nod incl
  have diff (xs : List (Fin n)) :
      (xs.map (level E)).sum + (xs.filter (fun x => decide (x ∈ picked E k))).length ≤
      (xs.map (level (step T k E))).sum +
      ((xs.filter (fun x => decide (x ∈ picked E k))).filter stay).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := levelStep s k x
      by_cases p : x ∈ picked E k
      · by_cases e : level E x = level (step T k E) x <;>
          simp [p,stay,e] at ih ⊢ <;> omega
      simp [p] at ih ⊢; omega
  have h : mass E + l.length ≤ mass (step T k E) + (l.filter stay).length :=
    diff (List.finRange n)
  have := low z (sub z hz)
  omega

theorem scaledLedger (T : TransitiveTournament n) (k m q : Nat) (hk : 2 ≤ k)
    (more : ∀ i, i ≤ q → stops m (run T k i) ≠ true) :
    ∃ d ≤ n.log2, q*(k-1) ≤ mass (run T k q) + count (run T k q)*(n.log2+(k-1)) + d ∧
    (count (run T k (q+1)) ≤ count (run T k q) →
      ∀ x ∈ picked (run T k q) k, d ≤ level (run T k q) x) := by
  induction q with
  | zero => exact ⟨0,Nat.zero_le _,by simp,fun _ _ _ => Nat.zero_le _⟩
  | succ q ih =>
    obtain ⟨d,cap,b,low⟩ := ih (fun i hi => more i (by omega))
    obtain ⟨s,f⟩ := allRounds T k q
    have mono : mass (run T k q) ≤ mass (run T k (q+1)) :=
      (sumBound (List.finRange n) _ _ (levelStep s k)).1
    have pc : count (run T k q) ≤ count (run T k (q+1)) := persistent s k
    by_cases flat : count (run T k (q+1)) ≤ count (run T k q)
    · have same := Nat.le_antisymm flat pc
      specialize low flat
      have next (x : Fin n) (p : x ∈ picked (run T k q) k)
          (h : count (run T k (q+2)) ≤ count (run T k (q+1)))
          (y : Fin n) (r : y ∈ picked (run T k (q+1)) k) :
          level (run T k q) x ≤ level (run T k (q+1)) y := by
        have c := phaseInterval T k q (q+1) (by omega) p r (Nat.le_trans h flat)
        apply logMono
        · rw [sizeEq s]; omega
        rw [sizeEq s,sizeEq (allRounds T k (q+1)).1]
        omega
      obtain ⟨x,p,g⟩ := scaledCharge s f k m d hk flat (more (q+1) (by omega)) low
      change mass (run T k q) + d + (k-1) ≤ mass (run T k (q+1)) + level (run T k q) x at g
      exact ⟨_,levelCap s x,by rw [same,Nat.succ_mul]; omega,next x p⟩
    have c := Nat.mul_le_mul_right (n.log2+(k-1))
      (show count (run T k q)+1 ≤ count (run T k (q+1)) by omega)
    rw [Nat.succ_mul] at c
    exact ⟨0,Nat.zero_le _,by rw [Nat.succ_mul]; omega,fun _ _ _ => Nat.zero_le _⟩

theorem scaledWidths (T : TransitiveTournament n) (k m : Nat) (hk : 2 ≤ k) (le : m ≤ n) :
    stopsWithin T k m ((n*n.log2 + m*(n.log2+(k-1)))/(k-1)) [] = true := by
  apply Classical.byContradiction
  intro fail
  let cost := n*n.log2 + m*(n.log2+(k-1))
  let q := cost/(k-1)
  have h := noStop T k m q 0 fail
  obtain ⟨d,cap,b,_⟩ := scaledLedger T k m q hk (fun i hi => h i (Nat.zero_le _) (by omega))
  obtain ⟨s,f⟩ := allRounds T k q
  have w := Nat.lt_of_not_ge (fun e => h q (Nat.zero_le _) (by omega) ((threshold s f m le).mpr e))
  have c := Nat.mul_le_mul_right (n.log2+(k-1)) w
  rw [Nat.succ_mul] at c
  have u := (sumBound (List.finRange n) _ (fun _ => n.log2) (levelCap s)).1
  have v : mass (run T k q) ≤ n*n.log2 := by
    have eq (l : List (Fin n)) : (l.map (fun _ => n.log2)).sum = l.length*n.log2 := by
      induction l with
      | nil => simp
      | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
    rw [eq,List.length_finRange] at u
    exact u
  have upper : (q+1)*(k-1) ≤ cost := by
    rw [Nat.succ_mul]
    unfold cost
    omega
  have z : q+1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr upper
  omega
#print axioms scaledWidths
end Growth

namespace Growth
open Forest
theorem uniformLog {n : Nat} (k m : Nat) (hk : 2 ≤ k) (kn : k ≤ n) (le : m ≤ n) :
    ∃ q : Nat, q*k ≤ n*(12*n.log2+16) ∧
      ∀ T : TransitiveTournament n, stopsWithin T k m q [] = true := by
  by_cases wide : 4*(n.log2+2) ≤ k
  · let L := n.log2+1
    let q := (n*L + m*(2*(L+1)))/(k-2*(L+1))
    have cap : n < 2^L := (Nat.log2_lt (by omega)).mp (by unfold L; omega)
    have room : 2*(L+1) < k := by unfold L; omega
    refine ⟨q+1,?_,fun T => variableBudget T k m 2 L L le (by decide) cap
      (Nat.le_of_lt cap) room⟩
    have h : q*(k-2*(L+1)) ≤ n*L + m*(2*(L+1)) := Nat.div_mul_le_self _ _
    have b := Nat.mul_le_mul_left q (show k ≤ 2*(k-2*(L+1)) by unfold L; omega)
    rw [Nat.mul_left_comm q 2] at b
    have e := Nat.mul_le_mul_right (2*(L+1)) le
    have l : (n*L + n*(2*(L+1)))*2+n ≤ n*(12*n.log2+16) := by
      rw [← Nat.mul_add,Nat.mul_assoc,← Nat.mul_succ]
      apply Nat.mul_le_mul_left
      unfold L; omega
    rw [Nat.succ_mul]
    omega
  let q := (n*n.log2 + m*(n.log2+(k-1)))/(k-1)
  refine ⟨q,?_,fun T => scaledWidths T k m hk le⟩
  have h : q*(k-1) ≤ n*n.log2 + m*(n.log2+(k-1)) := Nat.div_mul_le_self _ _
  have e := Nat.mul_le_mul_right (n.log2+(k-1)) le
  have b := Nat.mul_le_mul_left q (show k ≤ (k-1)+1 by omega)
  rw [Nat.mul_succ] at b
  have c := Nat.mul_le_mul_left n (show k-1 ≤ 4*n.log2+7 by omega)
  have r := Nat.mul_le_mul_left q (show 1 ≤ k-1 by omega)
  rw [Nat.mul_one] at r
  rw [Nat.mul_add n] at e
  rw [Nat.mul_add,Nat.mul_left_comm] at c
  rw [Nat.mul_add,Nat.mul_left_comm]
  unfold q at *; omega
#print axioms uniformLog
end Growth

namespace Growth
open Forest
variable {n : Nat}
theorem binSlow (T : TransitiveTournament n) (k a d : Nat)
    (E : Edges n) (s : sound T E) (f : forest E) (flat : count (step T k E) ≤ count E)
    (xs : List (Fin n)) (nd : xs.Nodup)
    (sel : ∀ x ∈ xs, x ∈ picked E k) (dep : ∀ x ∈ xs, level E x = d) :
    S a (xs.map (measure T k E)) ≤ 2*a := by
  obtain ⟨ys,p,o⟩ := arrange T xs nd
  apply Nat.le_trans (Nat.le_of_eq ((p.map (measure T k E)).filter
    (fun v => !(fast a v))).length_eq)
  have ord (zs : List (Fin n)) (sub : zs ⊆ ys)
      (order : zs.Pairwise fun x y => T.rank x < T.rank y) (nod : zs.Nodup) :
      S a (zs.map (measure T k E)) ≤ 2*a := by
    induction zs with
    | nil => simp [S]
    | cons x zs ih =>
      have mem : ∀ u ∈ x::zs, u ∈ xs := fun u h => p.mem_iff.mpr (sub h)
      have pick := fun u h => sel u (mem u h)
      have depth := fun u h => rootDepth s f k flat (pick u h)
      have q := separate T k E s f (count E) _ nod depth
      have w := nested T k E s _ order pick
      rw [List.map_cons,covers] at w
      have upper := inclusion _ _ q w.1
      change weight ((x::zs).map (tree T k E)) ≤ size (step T k E) x at upper
      by_cases b : fast a (measure T k E x) = true
      · simp only [S,List.map_cons,List.filter_cons,b,Bool.not_true, Bool.false_eq_true,ite_false]
        exact ih (fun _ h => sub (List.mem_cons_of_mem _ h))
          (List.pairwise_cons.mp order).2 (List.nodup_cons.mp nod).2
      have low (l : List (Fin n)) (h : l ⊆ xs) :
          l.length*2^d ≤ weight (l.map (tree T k E)) := by
        induction l with
        | nil => simp [weight]
        | cons y l hi =>
          specialize hi (fun _ m => h (List.mem_cons_of_mem _ m))
          have v : 2^d ≤ size E y := by
            rw [← dep y (h (by simp))]
            exact (Nat.le_log2 (by rw [sizeEq s]; omega)).mp (Nat.le_refl _)
          simp only [weight,List.map_cons,List.flatMap_cons,List.length_append,
            List.length_cons,Nat.succ_mul] at hi ⊢
          change 2^d ≤ (tree T k E y).prior.length at v
          omega
      have bound := low _ mem
      have u : size E x < 2^(d+1) := by
        rw [← dep x (mem x (by simp))]
        exact (Nat.log2_lt (by rw [sizeEq s]; omega)).mp (Nat.lt_succ_self _)
      have v : size (step T k E) x < a*size E x := by
        simp only [fast,decide_eq_true_eq] at b
        exact Nat.lt_of_not_ge b
      have t := Nat.mul_le_mul_left a (Nat.le_of_lt u)
      rw [Nat.pow_succ,Nat.mul_comm _ 2,← Nat.mul_assoc,Nat.mul_comm a 2] at t
      have len : (x::zs).length ≤ 2*a :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans bound (Nat.le_trans upper
          (Nat.le_trans (Nat.le_of_lt v) t))) (Nat.pow_pos (by decide))
      unfold S
      apply Nat.le_trans (List.length_filter_le _ _)
      simpa using len
  exact ord ys (fun _ h => h) o (p.nodup_iff.mp nd)
theorem binLayers (T : TransitiveTournament n) (k a : Nat)
    (E : Edges n) (s : sound T E) (f : forest E) (flat : count (step T k E) ≤ count E)
    (d h : Nat) (xs : List (Fin n)) (nd : xs.Nodup)
    (sel : ∀ x ∈ xs, x ∈ picked E k)
    (dep : ∀ x ∈ xs, d ≤ level E x ∧ level E x < d+h) :
    S a (xs.map (measure T k E)) ≤ h*(2*a) := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [S]
    | cons x xs => have := dep x (by simp); omega
  | succ h ih =>
    let p := fun x => decide (level E x = d+h)
    have u := binSlow T k a (d+h) E s f flat (xs.filter p) (nd.filter _)
      (fun x hx => sel x (List.mem_filter.mp hx).1)
      (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    have v := ih (xs.filter fun x => !p x) (nd.filter _)
      (fun x hx => sel x (List.mem_filter.mp hx).1) (by
        intro x hx
        obtain ⟨g,e⟩ := List.mem_filter.mp hx
        have := dep x g
        simp [p] at e
        omega)
    have z := (((List.filter_append_perm p xs).map (measure T k E)).filter
      (fun v => !(fast a v))).length_eq
    rw [List.map_append,List.filter_append,List.length_append] at z
    unfold S at *
    rw [Nat.succ_mul]
    omega

theorem binLedger (T : TransitiveTournament n) (k m q a : Nat) (hk : 2 ≤ k)
    (more : ∀ i, i ≤ q → stops m (run T k i) ≠ true) :
    ∃ d ≤ n.log2, S a (rounds T k q) ≤ q*(2*a) + count (run T k q)*(n.log2*(2*a)+k) + d*(2*a) ∧
    (count (run T k (q+1)) ≤ count (run T k q) →
      ∀ x ∈ picked (run T k q) k, d ≤ level (run T k q) x) := by
  induction q with
  | zero => exact ⟨0,Nat.zero_le _,by simp [S,rounds],fun _ _ _ => Nat.zero_le _⟩
  | succ q ih =>
    obtain ⟨d,cap,b,low⟩ := ih (fun i hi => more i (by omega))
    obtain ⟨s,f⟩ := allRounds T k q
    let xs := participants (run T k q) k
    have len : xs.length = k := full T k m _ s (more (q+1) (by omega))
    have sel : ∀ x ∈ xs, x ∈ picked (run T k q) k := by simp [xs,participants]
    have eq : S a (rounds T k (q+1)) = S a (rounds T k q) +
        S a (xs.map (measure T k (run T k q))) := by
      simp [S,rounds,List.range_succ,xs]
    have pc : count (run T k q) ≤ count (run T k (q+1)) := persistent s k
    by_cases flat : count (run T k (q+1)) ≤ count (run T k q)
    · have same := Nat.le_antisymm flat pc
      specialize low flat
      have next (x : Fin n) (p : x ∈ picked (run T k q) k)
          (h : count (run T k (q+2)) ≤ count (run T k (q+1)))
          (y : Fin n) (r : y ∈ picked (run T k (q+1)) k) :
          level (run T k q) x ≤ level (run T k (q+1)) y := by
        have c := phaseInterval T k q (q+1) (by omega) p r (Nat.le_trans h flat)
        apply logMono
        · rw [sizeEq s]; omega
        rw [sizeEq s,sizeEq (allRounds T k (q+1)).1]
        omega
      obtain ⟨x,hx,top⟩ := topLevel (run T k q) xs (by omega)
      have p := sel x hx
      have g := binLayers T k a _ s f flat d (level (run T k q) x-d+1)
        xs ((List.nodup_finRange n).filter _) sel (by
          intro y hy
          have := low y (sel y hy)
          have := top y hy
          omega)
      have u := low x p
      rw [Nat.succ_mul,Nat.sub_mul] at g
      have v := Nat.mul_le_mul_right (2*a) u
      exact ⟨_,levelCap s x,by rw [same,Nat.succ_mul]; omega,next x p⟩
    have c := Nat.mul_le_mul_right (n.log2*(2*a)+k)
      (show count (run T k q)+1 ≤ count (run T k (q+1)) by omega)
    rw [Nat.succ_mul] at c
    have u := Nat.mul_le_mul_right (2*a) cap
    have z : S a (xs.map (measure T k (run T k q))) ≤ k := by
      unfold S
      apply Nat.le_trans (List.length_filter_le _ _)
      simp [len]
    exact ⟨0,Nat.zero_le _,by rw [Nat.succ_mul]; omega,fun _ _ _ => Nat.zero_le _⟩

theorem multiscale (T : TransitiveTournament n) (k m a l : Nat)
    (le : m ≤ n) (ha : 1 < a) (cap : n < a^l) (room : 2*a < k) :
    stopsWithin T k m ((n*l + m*(n.log2*(2*a)+k))/(k-2*a)) [] = true := by
  apply Classical.byContradiction
  intro fail
  let cost := n*l + m*(n.log2*(2*a)+k)
  let q := cost/(k-2*a)
  have h := noStop T k m q 0 fail
  have more := fun i (hi : i ≤ q) => h i (Nat.zero_le _) (by omega)
  obtain ⟨d,dc,b,_⟩ := binLedger T k m q a (by omega) more
  obtain ⟨s,f⟩ := allRounds T k q
  have w := Nat.lt_of_not_ge (fun e => more q (Nat.le_refl _) ((threshold s f m le).mpr e))
  have c := Nat.mul_le_mul_right (n.log2*(2*a)+k) w
  rw [Nat.succ_mul] at c
  have v := Nat.mul_le_mul_right (2*a) dc
  have u := fastTotal T k q a l ha cap
  have t := splitCount a (rounds T k q)
  have pow : n ≤ 2^(n.log2+1) := by
    by_cases e : n = 0
    · omega
    exact Nat.le_of_lt ((Nat.log2_lt e).mp (Nat.lt_succ_self _))
  have len := (sumRounds T k m q a _ pow more).1
  have upper : (q+1)*(k-2*a) ≤ cost := by
    rw [Nat.succ_mul,Nat.mul_sub]
    unfold cost
    omega
  have z : q+1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < k-2*a)).mpr upper
  omega
#print axioms multiscale
end Growth

namespace Growth
open Forest
theorem sparseRanking {n : Nat} (k m a l : Nat) (le : m ≤ n)
    (ha : 1 < a) (cap : n < a^l) (room : 4*a ≤ k)
    (small : m*(n.log2*(2*a)+k) ≤ n*l) :
    ∃ q : Nat, q*k ≤ 4*(n*l) ∧ ∀ T : TransitiveTournament n,
      stopsWithin T k m q [] = true := by
  let q := (n*l + m*(n.log2*(2*a)+k))/(k-2*a)
  refine ⟨q,?_,fun T => multiscale T k m a l le ha cap (by omega)⟩
  have u : q*(k-2*a) ≤ n*l + m*(n.log2*(2*a)+k) := Nat.div_mul_le_self _ _
  have v := Nat.mul_le_mul_left q (show k ≤ 2*(k-2*a) by omega)
  rw [Nat.mul_left_comm q 2] at v
  omega
#print axioms sparseRanking
end Growth
