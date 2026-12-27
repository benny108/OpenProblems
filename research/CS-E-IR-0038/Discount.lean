-- Bin Huang (@benny108), OpenAI Codex assistance. CS-E-IR-0038.
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
  [OrderedRing K] [OrderedAdd K]
namespace Slots
inductive Level where
  | first | second | third
open Level
def gain : Level → K
  | first => 4
  | second => 2
  | third => 1
def price (u v : K) : Level → K
  | first => 2*u+v
  | second => v
  | third => 0
structure Slot (K : Type) where
  weight : K
  ideal : Level
  actual : Level
def Zone (u v : K) (s : Slot K) : Prop :=
  match s.ideal with
  | first => u < s.weight
  | second => v < s.weight ∧ s.weight < u
  | third => s.weight < v

def value (f : Slot K → Level) (s : Slot K) := s.weight * gain (f s)
def net (u v : K) (f : Slot K → Level) (s : Slot K) :=
  value f s - price u v (f s)

theorem localGap (u v : K) (h : v<u) (s : Slot K) (z : Zone u v s) :
    net u v Slot.actual s ≤ net u v Slot.ideal s ∧
    (net u v Slot.actual s = net u v Slot.ideal s → s.actual=s.ideal) := by
  obtain ⟨w,i,a⟩ := s
  cases i <;> cases a <;> simp [Zone,net,value,gain,price] at * <;> grind

theorem totalGap (u v : K) (h : v<u) (xs : List (Slot K))
    (z : ∀ s ∈ xs, Zone u v s) :
    (xs.map (net u v Slot.actual)).sum ≤ (xs.map (net u v Slot.ideal)).sum ∧
    ((xs.map (net u v Slot.actual)).sum = (xs.map (net u v Slot.ideal)).sum →
      ∀ s ∈ xs, s.actual=s.ideal) := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have ha := localGap u v h a (z a (by simp))
    have hl := ih (fun s hs => z s (by simp [hs]))
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem split (u v : K) (f : Slot K → Level) (xs : List (Slot K)) :
    (xs.map (net u v f)).sum = (xs.map (value f)).sum -
      ((xs.map f).map (price u v)).sum := by
  induction xs with
  | nil => simp; grind
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,net]
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem permSum {l k : List K} (p : l.Perm k) : l.sum=k.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ i j => exact i.trans j

theorem optimal (u v : K) (h : v<u) (xs : List (Slot K))
    (z : ∀ s ∈ xs, Zone u v s)
    (p : (xs.map Slot.actual).Perm (xs.map Slot.ideal)) :
    (xs.map (value Slot.actual)).sum ≤ (xs.map (value Slot.ideal)).sum ∧
    ((xs.map (value Slot.actual)).sum = (xs.map (value Slot.ideal)).sum ↔
      ∀ s ∈ xs, s.actual=s.ideal) := by
  have e := permSum (p.map (price u v))
  have t := totalGap u v h xs z
  rw [split,split,e] at t
  refine ⟨by grind,fun he => t.2 (by rw [he]),fun he => ?_⟩
  have m : xs.map (value Slot.actual) = xs.map (value Slot.ideal) := by
    apply List.map_congr_left
    intro s hs
    unfold value
    rw [he s hs]
  rw [m]
end Slots
#print axioms Slots.optimal

namespace Slots.Graph
open Level
-- A vertex is represented by the ranked positions of its incident edges.
structure Vertex where
  x : Nat
  y : Nat
  z : Nat
def edges (r : Vertex) := [r.x,r.y,r.z]
def block (n j : Nat) : Level :=
  if j<n then first else if j<2*n then second else third
def proper (n : Nat) (r : Vertex) :=
  block n r.x ≠ block n r.y ∧ block n r.x ≠ block n r.z ∧ block n r.y ≠ block n r.z
def row (n : Nat) (w : Nat → K) (r : Vertex) : List (Slot K) :=
  [⟨w r.x,block n r.x,first⟩,⟨w r.y,block n r.y,second⟩,⟨w r.z,block n r.z,third⟩]
def columns (n : Nat) := List.range n ++ List.range n
def positions (n i : Nat) := [i,n+i,2*n+i]
def cubic (n : Nat) (rs : List Vertex) :=
  rs.length=2*n ∧ (∀ r ∈ rs, r.x<r.y ∧ r.y<r.z) ∧
  (rs.flatMap edges).Perm ((columns n).flatMap (positions n))

omit [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem labels (n : Nat) (w : Nat → K) (rs : List Vertex) (g : cubic n rs) :
    ((rs.flatMap (row n w)).map Slot.actual).Perm
      ((rs.flatMap (row n w)).map Slot.ideal) := by
  have e := g.2.2.map (block n)
  have a : (rs.flatMap (row n w)).map Slot.ideal =
      (rs.flatMap edges).map (block n) := by
    clear e g
    induction rs with
    | nil => rfl
    | cons r l ih =>
      simp only [List.flatMap_cons,List.map_append]
      rw [ih]
      rfl
  rw [a]
  apply List.Perm.trans _ e.symm
  have aux (l : List Vertex) (is : List Nat) (len : l.length=is.length)
      (ok : ∀ i ∈ is, i<n) :
      (l.flatMap (row n w)).map Slot.actual =
      (is.flatMap (positions n)).map (block n) := by
    induction l generalizing is with
    | nil => cases is <;> simp_all
    | cons r l ih =>
      cases is with
      | nil => simp at len
      | cons i is =>
        have hi := ok i (by simp)
        simp only [List.flatMap_cons,List.map_append]
        rw [ih is (by simpa using len) (by grind)]
        simp [row,positions,block,hi,show ¬n+i<n by omega,show n+i<2*n by omega,
          show ¬2*n+i<n by omega,show ¬2*n+i<2*n by omega]
  rw [aux rs (columns n) (by simp [columns,g.1]; omega) (by simp [columns])]

def ceiling (n : Nat) (w : Nat → K) :=
  (((columns n).flatMap (positions n)).map (fun j => w j * gain (block n j))).sum

def Margin (u v d w : K) : Level → Prop
  | first => u+d ≤ w
  | second => v+d ≤ w ∧ w+d ≤ u
  | third => w+d ≤ v

theorem strictLoss (u v d w : K) (h : v < u) (p : 0 < d) (i a : Level)
    (m : Margin u v d w i) :
    let s : Slot K := ⟨w,i,a⟩
    net u v Slot.actual s ≤ net u v Slot.ideal s ∧
    (i ≠ a → net u v Slot.actual s + d ≤ net u v Slot.ideal s) := by
  cases i <;> cases a <;> simp [Margin,net,value,gain,price] at * <;> grind

noncomputable def charge (n : Nat) (d : K) (r : Vertex) : K := by
  classical exact if proper n r then 0 else d

theorem stability (n : Nat) (w : Nat → K) (u v d : K) (h : v < u) (p : 0 < d)
    (sep : ∀ j, Margin u v d (w j) (block n j))
    (rs : List Vertex) (g : cubic n rs) :
    ((rs.flatMap (row n w)).map (value Slot.actual)).sum +
      (rs.map (charge n d)).sum ≤ ceiling n w := by
  have aux (l : List Vertex) :
      ((l.flatMap (row n w)).map (net u v Slot.actual)).sum +
        (l.map (charge n d)).sum ≤ ((l.flatMap (row n w)).map (net u v Slot.ideal)).sum := by
    induction l with
    | nil => simp; grind
    | cons r l ih =>
      have a := strictLoss u v d _ h p _ first (sep r.x)
      have b := strictLoss u v d _ h p _ second (sep r.y)
      have c := strictLoss u v d _ h p _ third (sep r.z)
      simp only [List.flatMap_cons,List.map_append,List.map_cons,List.sum_cons]
      simp only [row,List.cons_append,List.map_cons,List.map_nil,List.sum_cons,List.nil_append] at ih ⊢
      rw [charge]
      split
      · grind
      · rename_i bad
        have mis : block n r.x ≠ first ∨ block n r.y ≠ second ∨ block n r.z ≠ third := by
          unfold proper at bad; grind
        rcases mis with f|f|f
        · have := a.2 f; grind
        · have := b.2 f; grind
        · have := c.2 f; grind
  have eq : ((rs.flatMap (row n w)).map (value Slot.ideal)).sum = ceiling n w := by
    have a (l : List Vertex) : (l.flatMap (row n w)).map (value Slot.ideal) =
        (l.flatMap edges).map (fun j => w j * gain (block n j)) := by
      induction l with
      | nil => rfl
      | cons r l ih =>
        simp only [List.flatMap_cons,List.map_append]
        rw [ih]
        rfl
    rw [a]
    exact permSum (g.2.2.map _)
  have e := permSum ((labels n w rs g).map (price u v))
  have t := aux rs
  rw [Slots.split, Slots.split, e, eq] at t
  grind
end Slots.Graph
#print axioms Slots.Graph.stability

namespace Slots.Graph
open Level
def digit : Level → Nat
  | first => 1
  | second => 4
  | third => 16

theorem localBalance (n : Nat) (r : Vertex) :
    proper n r ↔ digit (block n r.x) + digit (block n r.y) + digit (block n r.z) = 21 := by
  unfold proper
  cases block n r.x <;> cases block n r.y <;> cases block n r.z <;> simp [digit]

def tally (n : Nat) (w : Nat → K) (l : List Vertex) (f : Slot K → Level) :=
  (((l.flatMap (row n w)).map f).map digit).sum

omit [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem tallyStep (n : Nat) (w : Nat → K) (l : List Vertex) (r : Vertex) :
    (tally n w (r::l) Slot.actual = 21 + tally n w l Slot.actual) ∧
    (tally n w (r::l) Slot.ideal =
      digit (block n r.x) + digit (block n r.y) + digit (block n r.z) + tally n w l Slot.ideal) := by
  simp [tally,row,digit,Nat.add_assoc]
  omega

theorem alternatives (n : Nat) (w : Nat → K) (d : K) (p : 0 < d) (l : List Vertex) :
    let A := tally n w l Slot.actual
    let B := tally n w l Slot.ideal
    let C := (l.map (charge n d)).sum
    ((∀ r ∈ l, proper n r) ∧ A = B ∧ C = 0) ∨ (A ≠ B ∧ C = d) ∨ d+d ≤ C := by
  induction l with
  | nil => simp [tally]
  | cons r l ih =>
    have t := tallyStep n w l r
    have e := localBalance n r
    simp only [List.forall_mem_cons,List.map_cons,List.sum_cons] at *
    rw [charge]
    split <;> grind

theorem natSum {l k : List Nat} (p : l.Perm k) : l.sum=k.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem doubledGap (n : Nat) (w : Nat → K) (u v d : K) (h : v < u) (p : 0 < d)
    (sep : ∀ j, Margin u v d (w j) (block n j))
    (rs : List Vertex) (g : cubic n rs) (bad : ¬ ∀ r ∈ rs, proper n r) :
    ((rs.flatMap (row n w)).map (value Slot.actual)).sum + (d+d) ≤ ceiling n w := by
  have e : tally n w rs Slot.actual = tally n w rs Slot.ideal :=
    natSum ((labels n w rs g).map digit)
  have a := alternatives n w d p rs
  have t := stability n w u v d h p sep rs g
  grind
theorem nearCertificate (n : Nat) (w : Nat → K) (u v d : K) (h : v < u) (p : 0 < d)
    (sep : ∀ j, Margin u v d (w j) (block n j))
    (rs : List Vertex) (g : cubic n rs)
    (near : ceiling n w < ((rs.flatMap (row n w)).map (value Slot.actual)).sum + (d+d)) :
    ∀ r ∈ rs, proper n r := by
  apply Classical.byContradiction
  intro bad
  have := doubledGap n w u v d h p sep rs g bad
  grind
#print axioms doubledGap
#print axioms nearCertificate
end Slots.Graph

namespace Slots.Graph
open Level

theorem boundaryMargin (n : Nat) (hn : 0 < n) (w : Nat → K)
    (mono : ∀ i j, i ≤ j → w j ≤ w i) (d : K) (p : 0 < d)
    (a : w n + (d+d) ≤ w (n-1)) (b : w (2*n) + (d+d) ≤ w (2*n-1)) :
    w (2*n)+d < w n+d ∧
    ∀ j, Margin (w n+d) (w (2*n)+d) d (w j) (block n j) := by
  have t := mono n (2*n-1) (by omega)
  constructor
  · grind
  intro j
  unfold block
  split
  · rename_i lt
    have := mono j (n-1) (by omega)
    simp only [Margin]
    grind
  split
  · have := mono j (2*n-1) (by omega)
    have := mono n j (by omega)
    simp only [Margin]
    grind
  have := mono (2*n) j (by omega)
  simp only [Margin]
  grind

theorem convexGap (n : Nat) (hn : 0 < n) (w : Nat → K)
    (dec : ∀ i, w (i+1) < w i)
    (conv : ∀ i, w (i+1) - w (i+2) ≤ w i - w (i+1))
    (rs : List Vertex) (g : cubic n rs) (bad : ¬ ∀ r ∈ rs, proper n r) :
    ((rs.flatMap (row n w)).map (value Slot.actual)).sum +
      (w (2*n-1) - w (2*n)) ≤ ceiling n w := by
  have mono (i j : Nat) (le : i ≤ j) : w j ≤ w i := by
    induction j with
    | zero => have : i = 0 := by omega
              subst i; exact le_refl _
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact le_refl _
      have := ih (by omega)
      have := dec j
      grind
  have jumps (i j : Nat) (le : i ≤ j) : w j - w (j+1) ≤ w i - w (i+1) := by
    induction j with
    | zero => have : i = 0 := by omega
              subst i; exact le_refl _
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact le_refl _
      have := ih (by omega)
      have := conv j
      grind
  have a := jumps (n-1) (2*n-1) (by omega)
  have b := dec (2*n-1)
  rw [show n-1+1 = n by omega,show 2*n-1+1 = 2*n by omega] at a
  rw [show 2*n-1+1 = 2*n by omega] at b
  let d := (w (2*n-1) - w (2*n)) / 2
  have eq : d+d = w (2*n-1) - w (2*n) := by
    unfold d
    grind
  have p : 0 < d := by grind
  obtain ⟨h,sep⟩ := boundaryMargin n hn w mono d p (by grind) (by grind)
  rw [← eq]
  exact doubledGap n w _ _ d h p sep rs g bad
#print axioms convexGap
end Slots.Graph

namespace Slots.Graph
open OrderedRing
theorem quotientPos (c x : K) (pc : 0 < c) (px : 0 < x) : 0 < c/x := by
  have e : c/x*x = c := Field.div_mul_cancel (by grind)
  apply Classical.byContradiction
  intro h
  have t := mul_le_mul_of_nonneg_right (show c/x ≤ 0 by grind) (show 0 ≤ x by grind)
  grind

theorem quotientDec (c x y : K) (pc : 0 < c) (px : 0 < x) (lt : x < y) :
    c/y < c/x := by
  have a : c/x*x = c := Field.div_mul_cancel (by grind)
  have b : c/y*y = c := Field.div_mul_cancel (by grind)
  have t := mul_lt_mul_of_pos_left lt (quotientPos c y pc (by grind))
  apply Classical.byContradiction
  intro h
  have v := mul_le_mul_of_nonneg_right (show c/x ≤ c/y by grind) (show 0 ≤ x by grind)
  grind

theorem quotientConv (c x y z : K) (pc : 0 < c) (px : 0 < x) (xy : x < y)
    (yz : y < z) (conc : z-y ≤ y-x) : c/y-c/z ≤ c/x-c/y := by
  have a : c/x*x = c := Field.div_mul_cancel (by grind)
  have b : c/y*y = c := Field.div_mul_cancel (by grind)
  have e : c/z*z = c := Field.div_mul_cancel (by grind)
  have u := mul_le_mul_of_nonneg_left conc (show 0 ≤ c/z by
    have := quotientPos c z pc (by grind); grind)
  have v := mul_le_mul_of_nonneg_right (show c/z ≤ c/x by
    have := quotientDec c x z pc px (by grind); grind) (show 0 ≤ y-x by grind)
  apply Classical.byContradiction
  intro h
  have t := mul_lt_mul_of_pos_right (show c/x-c/y < c/y-c/z by grind) (show 0 < y by grind)
  grind

theorem discountGap (n : Nat) (hn : 0 < n) (L : Nat → K)
    (pos : ∀ i, 0 < L i) (inc : ∀ i, L i < L (i+1))
    (conc : ∀ i, L (i+2) - L (i+1) ≤ L (i+1) - L i)
    (rs : List Vertex) (g : cubic n rs) (bad : ¬ ∀ r ∈ rs, proper n r) :
    let w := fun j => L 0 / L j
    ((rs.flatMap (row n w)).map (value Slot.actual)).sum +
      (w (2*n-1) - w (2*n)) ≤ ceiling n w :=
  convexGap n hn (fun j => L 0 / L j) (fun i => quotientDec (L 0) (L i) (L (i+1)) (pos 0) (pos i) (inc i))
    (fun i => quotientConv (L 0) (L i) (L (i+1)) (L (i+2)) (pos 0) (pos i) (inc i) (inc (i+1)) (conc i)) rs g bad
#print axioms discountGap
end Slots.Graph

namespace Slots.Graph
theorem logGap (n : Nat) (hn : 0 < n) (log : Nat → K)
    (inc : ∀ i j, 0 < i → i < j → log i < log j)
    (prod : ∀ i j, 0 < i → 0 < j → log (i*j) = log i + log j)
    (rs : List Vertex) (g : cubic n rs) (bad : ¬ ∀ r ∈ rs, proper n r) :
    let w := fun j => log 2 / log (j+2)
    ((rs.flatMap (row n w)).map (value Slot.actual)).sum +
      (w (2*n-1) - w (2*n)) ≤ ceiling n w := by
  have one := prod 1 1 (by decide) (by decide)
  simp only [Nat.one_mul] at one
  apply discountGap n hn (fun i => log (i+2)) _ _ _ rs g bad
  · intro i
    have := inc 1 (i+2) (by decide) (by omega)
    grind
  · intro i
    exact inc _ _ (by omega) (by omega)
  intro i
  have h : (i+2+2)*(i+2) < (i+1+2)*(i+1+2) := by
    have e : (i+2+2)*(i+2)+1 = (i+1+2)*(i+1+2) := by grind
    omega
  have p := inc _ _ (Nat.mul_pos (by omega) (by omega)) h
  rw [prod _ _ (by omega) (by omega),prod _ _ (by omega) (by omega)] at p
  grind
#print axioms logGap
end Slots.Graph
