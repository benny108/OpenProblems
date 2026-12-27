-- Bin Huang (@benny108), OpenAI Codex assistance. CS-E-IR-0038.
namespace Slots
inductive Level where
  | first | second | third
open Level
def gain : Level → Rat
  | first => 4
  | second => 2
  | third => 1
def price (u v : Rat) : Level → Rat
  | first => 2*u+v
  | second => v
  | third => 0
structure Slot where
  weight : Rat
  ideal : Level
  actual : Level
def Zone (u v : Rat) (s : Slot) : Prop :=
  match s.ideal with
  | first => u < s.weight
  | second => v < s.weight ∧ s.weight < u
  | third => s.weight < v

def value (f : Slot → Level) (s : Slot) := s.weight * gain (f s)
def net (u v : Rat) (f : Slot → Level) (s : Slot) :=
  value f s - price u v (f s)

theorem localGap (u v : Rat) (h : v<u) (s : Slot) (z : Zone u v s) :
    net u v Slot.actual s ≤ net u v Slot.ideal s ∧
    (net u v Slot.actual s = net u v Slot.ideal s → s.actual=s.ideal) := by
  obtain ⟨w,i,a⟩ := s
  cases i <;> cases a <;> simp [Zone,net,value,gain,price] at * <;> grind

theorem totalGap (u v : Rat) (h : v<u) (xs : List Slot)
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

theorem split (u v : Rat) (f : Slot → Level) (xs : List Slot) :
    (xs.map (net u v f)).sum = (xs.map (value f)).sum -
      ((xs.map f).map (price u v)).sum := by
  induction xs with
  | nil => simp; grind
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,net]
    grind

theorem permSum {l k : List Rat} (p : l.Perm k) : l.sum=k.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ i j => exact i.trans j

theorem optimal (u v : Rat) (h : v<u) (xs : List Slot)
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
def row (n : Nat) (w : Nat → Rat) (r : Vertex) : List Slot :=
  [⟨w r.x,block n r.x,first⟩,⟨w r.y,block n r.y,second⟩,⟨w r.z,block n r.z,third⟩]
def columns (n : Nat) := List.range n ++ List.range n
def positions (n i : Nat) := [i,n+i,2*n+i]
def cubic (n : Nat) (rs : List Vertex) :=
  rs.length=2*n ∧ (∀ r ∈ rs, r.x<r.y ∧ r.y<r.z) ∧
  (rs.flatMap edges).Perm ((columns n).flatMap (positions n))

theorem labels (n : Nat) (w : Nat → Rat) (rs : List Vertex) (g : cubic n rs) :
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

def ceiling (n : Nat) (w : Nat → Rat) :=
  (((columns n).flatMap (positions n)).map (fun j => w j * gain (block n j))).sum

theorem certificate (n : Nat) (w : Nat → Rat) (u v : Rat) (h : v<u)
    (sep : ∀ j : Nat, Zone u v ⟨w j, block n j, first⟩)
    (rs : List Vertex) (g : cubic n rs) :
    let score := ((rs.flatMap (row n w)).map (value Slot.actual)).sum
    score ≤ ceiling n w ∧ (score = ceiling n w ↔ ∀ r ∈ rs, proper n r) := by
  have z : ∀ s ∈ rs.flatMap (row n w), Zone u v s := by
    intro s hs
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hs
    simp [row] at hr
    rcases hr with e|e|e
    · rw [e]; exact sep r.x
    · rw [e]; exact sep r.y
    · rw [e]; exact sep r.z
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
  have t := optimal u v h _ z (labels n w rs g)
  rw [eq] at t
  refine ⟨t.1,t.2.trans ?_⟩
  simp only [List.mem_flatMap,forall_exists_index,and_imp]
  have ord := g.2.1
  constructor
  · intro ok r hr
    have x := ok (⟨w r.x,block n r.x,first⟩) r hr (by simp [row])
    have y := ok (⟨w r.y,block n r.y,second⟩) r hr (by simp [row])
    have zz := ok (⟨w r.z,block n r.z,third⟩) r hr (by simp [row])
    unfold proper
    grind
  · intro ok s r hr hs
    have o := ord r hr
    have d := ok r hr
    simp [row] at hs
    unfold proper block at d
    unfold block at hs
    grind
end Slots.Graph
#print axioms Slots.Graph.certificate
