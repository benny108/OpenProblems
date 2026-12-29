import Init

/-! The deterministic design in Theorem 2, over the rationals.
Only squared weights are needed. The tag distinguishes repeated parameter values.
All lists retain multiplicity. -/
namespace AuditSplit

structure Item where
  tag : Nat
  d : Rat
  e : Rat
  lo : 0 ≤ e
  mid : e ≤ d
  hi : d ≤ 1/2

abbrev Block := List Item
def t (x : Item) := x.d^2
def r (x : Item) := (x.d-x.e)^2

theorem tBounds (x : Item) : 0 ≤ t x ∧ t x ≤ 1/4 := by
  have lo := x.lo
  have mid := x.mid
  have hi := x.hi
  have a : 0 ≤ x.d := by grind
  have b := Rat.mul_nonneg a a
  have c := Rat.mul_nonneg (show 0 ≤ 1/2-x.d by grind) (show 0 ≤ 1/2+x.d by grind)
  unfold t
  grind

theorem rPos (x : Item) : 0 ≤ r x := by
  have mid := x.mid
  have a : 0 ≤ x.d-x.e := by grind
  have b := Rat.mul_nonneg a a
  unfold r
  grind

def total {α} (f : α → Rat) : List α → Rat
  | [] => 0
  | x::xs => f x + total f xs

theorem totalAppend {α} (f : α → Rat) (a b : List α) :
    total f (a ++ b) = total f a + total f b := by
  induction a with
  | nil => simp [total]; grind
  | cons x xs ih => simp only [List.cons_append,total,ih]; grind

theorem totalFlatten {α} (f : α → Rat) (xs : List (List α)) :
    total f xs.flatten = total (total f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatten_cons,totalAppend,ih,total]

def infoAt (s : Rat) (x : Item) := r x * min 1 (s - t x)
def info (xs : Block) := total (infoAt (total t xs)) xs

/- Close a chunk on reaching half a unit unless the tail has less than
half a unit. This merges the last short remainder into its predecessor.
Both masses are carried as running sums. -/
def scan (rev : Block) (a b : Rat) : Block → List Block
  | [] => [rev.reverse]
  | x::xs =>
    if 1/2 ≤ a ∧ 1/2 ≤ b then
      rev.reverse :: scan [x] (t x) (b - t x) xs
    else scan (x::rev) (a + t x) (b - t x) xs

def chunks (xs : Block) :=
  let m := total t xs
  if m ≤ 1 then [xs] else scan [] 0 m xs

theorem scanPreserves (xs rev : Block) (a b : Rat) :
    (scan rev a b xs).flatten = rev.reverse ++ xs := by
  induction xs generalizing rev a b with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan]
    split <;> simp [ih]

def regular (C : Block) := 1/2 ≤ total t C ∧ total t C ≤ 5/4

theorem scanMass (xs rev : Block) (a b : Rat)
    (ha : a = total t rev.reverse) (hb : b = total t xs)
    (low : 1/2 ≤ a+b) (high : a ≤ 3/4 ∨ a+b ≤ 5/4) :
    ∀ C ∈ scan rev a b xs, regular C := by
  induction xs generalizing rev a b with
  | nil =>
    simp only [total] at hb
    simp only [scan,List.forall_mem_cons,regular]
    grind
  | cons x xs ih =>
    have hx := tBounds x
    rw [total] at hb
    rw [scan]
    split
    · rw [List.forall_mem_cons]
      refine ⟨by unfold regular; grind, ih [x] _ _ ?_ ?_ ?_ ?_⟩
      · simp [total]; grind
      all_goals grind
    · apply ih
      · simp only [List.reverse_cons,totalAppend,total]; grind
      all_goals grind

theorem chunkCover (xs : Block) : (chunks xs).flatten = xs := by
  unfold chunks
  dsimp
  split
  · simp
  · simp [scanPreserves]

theorem largeRegular (xs : Block) (h : ¬total t xs ≤ 1) :
    ∀ C ∈ chunks xs, regular C := by
  unfold chunks
  dsimp
  rw [ite_eq_right h]
  apply scanMass xs [] 0 _ rfl rfl <;> grind

theorem upperMass (xs : Block) : ∀ C ∈ chunks xs, total t C ≤ 5/4 := by
  by_cases h : total t xs ≤ 1
  · simp [chunks,h]
    grind
  · exact fun C hc => (largeRegular xs h C hc).2

theorem discount (s m : Rat) (h : 1/2 ≤ m) (x : Item) :
    infoAt s x ≤ 4 * infoAt m x := by
  have bx := tBounds x
  have p := rPos x
  have a : min 1 (s-t x) ≤ 4 * min 1 (m-t x) := by
    simp only [Rat.min_def]
    grind
  have z := Rat.mul_le_mul_of_nonneg_left a p
  unfold infoAt
  grind

theorem retained (s m : Rat) (h : 1/2 ≤ m) (xs : Block) :
    total (infoAt s) xs ≤ 4 * total (infoAt m) xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total]
    have := discount s m h x
    grind

theorem retainedAll (s : Rat) (cs : List Block) (h : ∀ C ∈ cs, regular C) :
    total (total (infoAt s)) cs ≤ 4 * total info cs := by
  induction cs with
  | nil => simp [total]
  | cons C cs ih =>
    rw [List.forall_mem_cons] at h
    have u := ih h.2
    have v := retained s (total t C) h.1.1 C
    simp only [total,info] at *
    grind

theorem chunkBound (xs : Block) : info xs ≤ 4 * total info (chunks xs) := by
  by_cases h : total t xs ≤ 1
  · have small : chunks xs = [xs] := by simp [chunks,h]
    rw [small,total,total]
    have nonneg (ys : Block) (s : Rat) (hs : total t ys ≤ s) : 0 ≤ total (infoAt s) ys := by
      induction ys generalizing s with
      | nil => simp [total]
      | cons x ys ih =>
        rw [total] at hs
        have hn (zs : Block) : 0 ≤ total t zs := by
          induction zs with
          | nil => simp [total]
          | cons z zs hz =>
            rw [total]
            have := tBounds z
            grind
        have ht := hn ys
        have tx := tBounds x
        have pos := Rat.mul_nonneg (rPos x)
          (show 0 ≤ min 1 (s-t x) by simp only [Rat.min_def]; grind)
        have := ih s (by grind)
        rw [total]
        unfold infoAt at *
        grind
    have : 0 ≤ info xs := nonneg xs _ Rat.le_refl
    grind
  · have z := retainedAll (total t xs) (chunks xs) (largeRegular xs h)
    rw [← totalFlatten,chunkCover] at z
    exact z

/- The two lists returned by choose keep the original order on each side.
The four counters are sums of r and t on the already chosen sides, then
the remaining sums on the unassigned suffix. -/
abbrev Sides := Block × Block
def choose (a b R T : Rat) : Block → Sides
  | [] => ([],[])
  | x::xs =>
    let R' := R-r x
    let T' := T-t x
    if r x * (b+T'/2) ≥ t x * (a+R'/2) then
      let s := choose (a+r x) b R' T' xs
      (x::s.1,s.2)
    else
      let s := choose a (b+t x) R' T' xs
      (s.1,x::s.2)

def partition (C : Block) := choose 0 0 (total r C) (total t C) C
def weightSq (s : Sides) := total r s.1 * total t s.2

theorem choosePreserves (xs : Block) (a b R T : Rat) :
    let s := choose a b R T xs
    (s.1 ++ s.2).Perm xs := by
  induction xs generalizing a b R T with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [choose]
    split
    · exact .cons x (ih _ _ _ _)
    · exact List.perm_middle.trans (.cons x (ih _ _ _ _))

def diag (x : Item) := r x*t x
def potential (a b : Rat) (xs : Block) :=
  4*a*b + 2*a*total t xs + 2*b*total r xs + total r xs * total t xs - total diag xs

theorem nextLeft (x : Item) (xs : Block) (a b : Rat)
    (h : r x*(b + total t xs/2) ≥ t x*(a + total r xs/2)) :
    potential a b (x::xs) ≤ potential (a+r x) b xs := by
  simp only [potential,total,diag]
  grind

theorem nextRight (x : Item) (xs : Block) (a b : Rat)
    (h : ¬r x*(b + total t xs/2) ≥ t x*(a + total r xs/2)) :
    potential a b (x::xs) ≤ potential a (b+t x) xs := by
  simp only [potential,total,diag]
  grind

theorem chooseBound (xs : Block) (a b : Rat) :
    let s := choose a b (total r xs) (total t xs) xs
    potential a b xs ≤ 4 * (a + total r s.1) * (b + total t s.2) := by
  induction xs generalizing a b with
  | nil =>
    simp only [choose,potential,total]
    grind
  | cons x xs ih =>
    have hr : total r (x::xs)-r x = total r xs := by rw [total]; grind
    have ht : total t (x::xs)-t x = total t xs := by rw [total]; grind
    simp only [choose,hr,ht]
    split
    · rename_i h
      apply Rat.le_trans (nextLeft x xs a b h)
      simp only [total]
      have := ih (a+r x) b
      grind
    · rename_i h
      apply Rat.le_trans (nextRight x xs a b h)
      simp only [total]
      have := ih a (b+t x)
      grind

theorem uncap (m : Rat) (xs : Block) :
    total (infoAt m) xs ≤ total r xs * m - total diag xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    have le : min 1 (m-t x) ≤ m-t x := by rw [Rat.min_def]; grind
    have := Rat.mul_le_mul_of_nonneg_left le (rPos x)
    simp only [total,infoAt,diag] at *
    grind

theorem partitionBound (C : Block) : info C ≤ 4*weightSq (partition C) := by
  have a := uncap (total t C) C
  have b := chooseBound C 0 0
  simp only [potential] at b
  unfold info weightSq partition
  grind

theorem combine (cs : List Block) :
    total info cs ≤ 4*total (fun C => weightSq (partition C)) cs := by
  induction cs with
  | nil => simp only [total]; grind
  | cons C cs ih =>
    simp only [total]
    have h := partitionBound C
    grind

def energy (xs : Block) := total (fun C => weightSq (partition C)) (chunks xs)

theorem groupBound (xs : Block) : info xs ≤ 16 * energy xs := by
  have a := combine (chunks xs)
  have b := chunkBound xs
  unfold energy
  grind

theorem panelBound (groups : List Block) : total info groups ≤ 16 * total energy groups := by
  induction groups with
  | nil => simp only [total]; grind
  | cons g gs ih =>
    simp only [total]
    have h := groupBound g
    grind

/-- Coverage, range and deterministic energy of the split used by the test. -/
theorem design (groups : List Block) :
    (∀ g ∈ groups, (chunks g).flatten = g ∧
      ∀ C ∈ chunks g, total t C ≤ 5/4 ∧ ((partition C).1 ++ (partition C).2).Perm C ∧
        info C ≤ 4*weightSq (partition C)) ∧
    total info groups ≤ 16 * total energy groups := by
  refine ⟨?_,panelBound groups⟩
  intro g _
  refine ⟨chunkCover g,?_⟩
  intro C hc
  exact ⟨upperMass g C hc,choosePreserves C 0 0 (total r C) (total t C),partitionBound C⟩

#print axioms design
end AuditSplit
