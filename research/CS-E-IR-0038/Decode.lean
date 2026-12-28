import Boundless.Problems.Reserve.MachineModel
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

theorem certificate (n : Nat) (w : Nat → K) (u v : K) (h : v<u)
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

namespace Slots.Graph
-- Rows name incident edge IDs by colour, before ranking.
def coloured (n : Nat) (rs : List Vertex) (a b c : List Nat) : Prop :=
  rs.length = 2*n ∧ (a ++ b ++ c).Nodup ∧
  (rs.map Vertex.x).Perm (a ++ a) ∧
  (rs.map Vertex.y).Perm (b ++ b) ∧
  (rs.map Vertex.z).Perm (c ++ c)

def rank (order : List Nat) (r : Vertex) : Vertex :=
  ⟨order.idxOf r.x, order.idxOf r.y, order.idxOf r.z⟩

theorem transposeRows {α : Type} (rs : List α) (f g h : α → Nat) :
    (rs.flatMap fun r => [f r,g r,h r]).Perm (rs.map f ++ rs.map g ++ rs.map h) := by
  apply List.perm_iff_count.mpr
  intro j
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.count_append] at ih
    simp only [List.flatMap_cons,List.map_cons,List.count_append,List.count_cons,List.count_nil]
    omega

theorem enumerate (xs : List Nat) (d : xs.Nodup) :
    xs.map (fun i => xs.idxOf i) = List.range xs.length := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,d.idxOf_getElem]

theorem projection (rs : List Vertex) (f : Vertex → Nat) (xs : List Nat)
    (p : (rs.map f).Perm (xs++xs)) (len : rs.length=2*n)
    (order : List Nat) (d : xs.Nodup) (k : Nat)
    (offset : ∀ i ∈ xs, order.idxOf i=k+xs.idxOf i) :
    (rs.map (fun r => order.idxOf (f r))).Perm ((columns n).map (fun i => k+i)) ∧
    ∀ r ∈ rs, k ≤ order.idxOf (f r) ∧ order.idxOf (f r) < k+n := by
  have e := p.length_eq
  simp at e
  have z : xs.length=n := by omega
  constructor
  · have eq : xs.map (fun i => order.idxOf i) = (List.range n).map (fun i => k+i) := by
      rw [← z,← enumerate xs d,List.map_map]
      exact List.map_congr_left offset
    have t := p.map (fun i => order.idxOf i)
    rw [List.map_append,eq,List.map_map] at t
    unfold columns
    rw [List.map_append]
    exact t
  · intro r hr
    have a := p.mem_iff.mp (List.mem_map.mpr ⟨r,hr,rfl⟩ : f r ∈ rs.map f)
    have b : f r ∈ xs := by simpa using a
    rw [offset _ b]
    have := List.idxOf_lt_length_of_mem b
    omega

theorem construct (n : Nat) (rs : List Vertex) (a b c : List Nat)
    (h : coloured n rs a b c) :
    let order := a++b++c
    let ranked := rs.map (rank order)
    order.length=3*n ∧ cubic n ranked ∧ ∀ r ∈ ranked, proper n r := by
  obtain ⟨len,nd,px,py,pz⟩ := h
  obtain ⟨dab,dc,sep⟩ := List.nodup_append.mp nd
  obtain ⟨da,db,ab⟩ := List.nodup_append.mp dab
  have la := px.length_eq
  have lb := py.length_eq
  have lc := pz.length_eq
  simp at la lb lc
  let order := a++b++c
  obtain ⟨mx,hx⟩ := projection rs _ a px len order da 0 (by
    intro i hi
    simp [order,List.idxOf_append,hi])
  obtain ⟨my,hy⟩ := projection rs _ b py len order db n (by
    intro i hi
    have ne : i ∉ a := fun ha => ab i ha i hi rfl
    simp [order,List.idxOf_append,hi,ne]
    omega)
  obtain ⟨mz,hz⟩ := projection rs _ c pz len order dc (2*n) (by
    intro i hi
    have ne : i ∉ a++b := fun ha => sep i ha i hi rfl
    unfold order
    rw [List.idxOf_append,ite_eq_right ne,List.length_append]
    omega)
  have ranges (r : Vertex) (hr : r ∈ rs) :
      (rank order r).x < n ∧ n ≤ (rank order r).y ∧ (rank order r).y < 2*n ∧
      2*n ≤ (rank order r).z ∧ (rank order r).z < 3*n := by
    have := hx r hr
    have := hy r hr
    have := hz r hr
    unfold rank
    simp only
    omega
  refine ⟨by simp only [List.length_append]; omega,⟨by simp [len],?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have := ranges s hs
    change (rank order s).x < (rank order s).y ∧ (rank order s).y < (rank order s).z
    omega
  · rw [List.flatMap_map]
    have z := (mx.append my).append mz
    simp only [Nat.zero_add] at z
    exact (transposeRows rs (fun r => order.idxOf r.x) (fun r => order.idxOf r.y)
      (fun r => order.idxOf r.z)).trans (z.trans
      (transposeRows (columns n) id (fun i => n+i) (fun i => 2*n+i)).symm)
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have := ranges s hs
    change proper n (rank order s)
    unfold proper block
    grind

theorem attain (n : Nat) (w : Nat → K) (u v : K) (h : v<u)
    (sep : ∀ j : Nat, Zone u v ⟨w j, block n j, Level.first⟩)
    (rs : List Vertex) (a b c : List Nat) (g : coloured n rs a b c) :
    ∃ order : List Nat, order.Nodup ∧ order.length=3*n ∧
      cubic n (rs.map (rank order)) ∧
      (((rs.map (rank order)).flatMap (row n w)).map (value Slot.actual)).sum = ceiling n w := by
  obtain ⟨len,ok,p⟩ := construct n rs a b c g
  exact ⟨a++b++c,g.2.1,len,ok,(certificate n w u v h sep _ ok).2.mpr p⟩
end Slots.Graph
#print axioms Slots.Graph.attain

namespace Slots.Graph
def byColour (colour : Nat → Nat) (j : Nat) (es : List Nat) :=
  es.filter (fun e => colour e == j)

theorem byClass (rs : List Vertex) (es : List Nat) (colour : Nat → Nat)
    (inc : (rs.flatMap edges).Perm (es++es)) (j : Nat) (f : Vertex → Nat)
    (one : ∀ r ∈ rs, byColour colour j (edges r) = [f r]) :
    (rs.map f).Perm (byColour colour j es ++ byColour colour j es) := by
  have eq : byColour colour j (rs.flatMap edges) = rs.map f := by
    clear inc
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have u := one r (by simp)
      have v := ih (by intro s hs; exact one s (by simp [hs]))
      unfold byColour at *
      rw [List.flatMap_cons,List.filter_append,u,v]
      rfl
  rw [← eq]
  unfold byColour
  rw [← List.filter_append]
  exact inc.filter _

theorem fromInput (n : Nat) (rs : List Vertex) (es : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (colour : Nat → Nat)
    (ok : ∀ r ∈ rs, (edges r |>.map colour).Perm [0,1,2]) :
    ∃ sort : Vertex → Vertex, (∀ r ∈ rs, (edges (sort r)).Perm (edges r)) ∧
    ∃ a b c : List Nat, (a++b++c).Perm es ∧ coloured n (rs.map sort) a b c := by
  let pick := fun (j : Nat) (r : Vertex) => (byColour colour j (edges r)).headD 0
  have localOrder (r : Vertex) (hr : r ∈ rs) :
      byColour colour 0 (edges r)=[pick 0 r] ∧
      byColour colour 1 (edges r)=[pick 1 r] ∧
      byColour colour 2 (edges r)=[pick 2 r] ∧
      [pick 0 r,pick 1 r,pick 2 r].Perm (edges r) := by
    have p := ok r hr
    have e (j : Nat) (hj : j ∈ [0,1,2]) := p.mem_iff.mpr hj
    have e0 := e 0 (by simp)
    have e1 := e 1 (by simp)
    have e2 := e 2 (by simp)
    simp [edges] at e0 e1 e2
    unfold pick byColour edges
    simp only [List.filter_cons,List.filter_nil]
    grind
  let sort := fun r => Vertex.mk (pick 0 r) (pick 1 r) (pick 2 r)
  have orig : ((rs.map sort).flatMap edges).Perm (rs.flatMap edges) := by
    rw [List.flatMap_map]
    suffices ∀ xs : List Vertex, (∀ r ∈ xs, r ∈ rs) →
        (xs.flatMap (edges ∘ sort)).Perm (xs.flatMap edges) from this rs (by simp)
    intro xs
    induction xs with
    | nil => simp
    | cons r xs ih =>
      intro sub
      rw [List.flatMap_cons,List.flatMap_cons]
      exact (localOrder r (sub r (by simp))).2.2.2.append (ih (by intro s hs; exact sub s (by simp [hs])))
  have x := byClass rs es colour inc 0 (pick 0) (fun r hr => (localOrder r hr).1)
  have y := byClass rs es colour inc 1 (pick 1) (fun r hr => (localOrder r hr).2.1)
  have z := byClass rs es colour inc 2 (pick 2) (fun r hr => (localOrder r hr).2.2.1)
  have m := (transposeRows rs (pick 0) (pick 1) (pick 2)).trans ((x.append y).append z)
  rw [List.flatMap_map] at orig
  have q := m.symm.trans (orig.trans inc)
  have perm : (byColour colour 0 es ++ byColour colour 1 es ++ byColour colour 2 es).Perm es := by
    apply List.perm_iff_count.mpr
    intro e
    have := List.perm_iff_count.mp q e
    simp only [List.count_append] at *
    omega
  refine ⟨sort,fun r hr => (localOrder r hr).2.2.2,_,_,_,perm,by simp [len],
    perm.nodup_iff.mpr nd,?_,?_,?_⟩
  · rw [List.map_map]; exact x
  · rw [List.map_map]; exact y
  · rw [List.map_map]; exact z
end Slots.Graph
#print axioms Slots.Graph.fromInput

namespace Slots.Graph
theorem colouredRanking (n : Nat) (w : Nat → K) (u v : K) (h : v<u)
    (sep : ∀ j : Nat, Zone u v ⟨w j, block n j, Level.first⟩)
    (rs : List Vertex) (es : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (colour : Nat → Nat) (ok : ∀ r ∈ rs, (edges r |>.map colour).Perm [0,1,2]) :
    ∃ (order : List Nat) (sort : Vertex → Vertex), order.Perm es ∧
      (∀ r ∈ rs, (edges (sort r)).Perm (edges r)) ∧
      cubic n ((rs.map sort).map (rank order)) ∧
      ((((rs.map sort).map (rank order)).flatMap (row n w)).map
         (value Slot.actual)).sum = ceiling n w := by
  obtain ⟨sort,hs,a,b,c,perm,g⟩ := fromInput n rs es len nd inc colour ok
  obtain ⟨_,cub,p⟩ := construct n (rs.map sort) a b c g
  exact ⟨a++b++c,sort,perm,hs,cub,(certificate n w u v h sep _ cub).2.mpr p⟩
end Slots.Graph
#print axioms Slots.Graph.colouredRanking

namespace Slots.Graph
def arrange (r : Vertex) : Vertex :=
  if r.x ≤ r.y then
    if r.y ≤ r.z then r else if r.x ≤ r.z then ⟨r.x,r.z,r.y⟩ else ⟨r.z,r.x,r.y⟩
  else if r.x ≤ r.z then ⟨r.y,r.x,r.z⟩ else if r.y ≤ r.z then ⟨r.y,r.z,r.x⟩ else ⟨r.z,r.y,r.x⟩

theorem rearranged (r : Vertex) : (edges (arrange r)).Perm (edges r) := by
  apply List.perm_iff_count.mpr
  intro i
  unfold arrange
  split <;> repeat' first | rfl | split | (simp only [edges,List.count_cons]; omega)

theorem strict (r : Vertex) (h : (edges r).Nodup) :
    (arrange r).x < (arrange r).y ∧ (arrange r).y < (arrange r).z := by
  simp [edges] at h
  unfold arrange
  grind

theorem blocks (n : Nat) :
    ((columns n).flatMap (positions n)).Perm (List.range (3*n) ++ List.range (3*n)) := by
  refine (transposeRows (columns n) id (fun i => n+i) (fun i => 2*n+i)).trans ?_
  have q : List.range (3*n) = List.range n ++ (List.range n).map (fun i => n+i) ++
      (List.range n).map (fun i => 2*n+i) := by
    rw [show 3*n=2*n+n by omega,List.range_add]
    rw [show List.range (2*n)=List.range n ++ (List.range n).map (fun i => n+i) by
      rw [show 2*n=n+n by omega,List.range_add]]
  apply List.perm_iff_count.mpr
  intro i
  simp only [columns,q,List.map_id,List.map_append,List.count_append]
  omega

def ranked (order : List Nat) (r : Vertex) := arrange (rank order r)

theorem injectIndex (order : List Nat) (a b : Nat) (ha : a ∈ order) (hb : b ∈ order)
    (e : order.idxOf a = order.idxOf b) : a=b := by
  have x := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have y := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  grind

theorem allRanks (n : Nat) (rs : List Vertex) (es order : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (distinct : ∀ r ∈ rs, (edges r).Nodup) (perm : order.Perm es) :
    cubic n (rs.map (ranked order)) := by
  have sz : (rs.flatMap edges).length=3*rs.length := by
    clear len inc distinct
    induction rs with
    | nil => simp
    | cons r rs ih => rw [List.flatMap_cons,List.length_append,ih]; simp [edges]; omega
  have size : order.length=3*n := by
    have e := inc.length_eq
    rw [List.length_append] at e
    rw [perm.length_eq]
    omega
  refine ⟨by simp [len],?_,?_⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    apply strict
    have mem (i : Nat) (hi : i ∈ edges r) : i ∈ order := by
      have := inc.mem_iff.mp (List.mem_flatMap.mpr ⟨r,hr,hi⟩)
      exact perm.mem_iff.mpr (by simpa using this)
    have x := mem r.x (by simp [edges])
    have y := mem r.y (by simp [edges])
    have z := mem r.z (by simp [edges])
    have d := distinct r hr
    simp [edges,rank] at d ⊢
    grind [injectIndex]
  · have p : ((rs.map (ranked order)).flatMap edges).Perm
        ((rs.flatMap edges).map (fun i => order.idxOf i)) := by
      clear inc distinct sz len
      induction rs with
      | nil => simp
      | cons r rs ih =>
        rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append]
        exact (rearranged (rank order r)).append ih
    have q := (inc.trans (perm.symm.append perm.symm)).map (fun i => order.idxOf i)
    rw [List.map_append,enumerate order (perm.nodup_iff.mpr nd),size] at q
    exact (p.trans q).trans (blocks n).symm

def paint (n : Nat) (j : Nat) := if j<n then 0 else if j<2*n then 1 else 2

theorem extract (n : Nat) (order : List Nat) (r : Vertex)
    (h : proper n (ranked order r)) :
    ((edges r).map (fun i => paint n (order.idxOf i))).Perm [0,1,2] := by
  have p := (rearranged (rank order r)).symm.map (paint n)
  refine p.trans ?_
  change ((edges (ranked order r)).map (paint n)).Perm _
  generalize ranked order r = s at *
  unfold proper block at h
  simp only [edges,List.map_cons,List.map_nil,paint]
  grind

theorem canonical (order : List Nat) (r s : Vertex) (p : (edges s).Perm (edges r))
    (h : (rank order s).x < (rank order s).y ∧ (rank order s).y < (rank order s).z) :
    ranked order r = rank order s := by
  have q : (edges (rank order s)).Perm (edges (rank order r)) :=
    p.map (fun i => order.idxOf i)
  have d : (edges (rank order s)).Pairwise (· < ·) := by simp [edges]; omega
  have e := strict (rank order r) (q.nodup_iff.mp (by simp [edges]; omega))
  have v : (edges (ranked order r)).Pairwise (· < ·) := by
    unfold ranked edges
    simp
    omega
  have eq := ((rearranged (rank order r)).trans q.symm).eq_of_pairwise
    (by intro a b _ _ x y; omega) v d
  change edges (ranked order r) = edges (rank order s) at eq
  generalize ranked order r = x at eq ⊢
  generalize rank order s = y at eq ⊢
  cases x
  cases y
  simp [edges] at eq
  grind

def score (n : Nat) (w : Nat → K) (rs : List Vertex) (order : List Nat) :=
  (((rs.map (ranked order)).flatMap (row n w)).map (value Slot.actual)).sum

theorem equivalence (n : Nat) (w : Nat → K) (u v : K) (h : v<u)
    (sep : ∀ j : Nat, Zone u v ⟨w j, block n j, Level.first⟩)
    (rs : List Vertex) (es : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (distinct : ∀ r ∈ rs, (edges r).Nodup) :
    (∀ order : List Nat, order.Perm es → score n w rs order ≤ ceiling n w) ∧
    ((∃ order : List Nat, order.Perm es ∧ score n w rs order = ceiling n w) ↔
      ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  have cert (order : List Nat) (p : order.Perm es) :=
    certificate n w u v h sep _ (allRanks n rs es order len nd inc distinct p)
  refine ⟨fun order p => (cert order p).1,?_,?_⟩
  · rintro ⟨order,p,eq⟩
    refine ⟨fun i => paint n (order.idxOf i),?_⟩
    intro r hr
    exact extract n order r ((cert order p).2.mp eq _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · rintro ⟨colour,ok⟩
    obtain ⟨order,sort,p,hs,cub,eq⟩ := colouredRanking n w u v h sep rs es len nd inc colour ok
    have same : rs.map (ranked order) = (rs.map sort).map (rank order) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro r hr
      apply canonical order r (sort r) (hs r hr)
      exact cub.2.1 _ (List.mem_map.mpr ⟨sort r,List.mem_map.mpr ⟨r,hr,rfl⟩,rfl⟩)
    refine ⟨order,p,?_⟩
    unfold score
    rw [same]
    exact eq
end Slots.Graph
#print axioms Slots.Graph.equivalence

namespace Slots.Graph
theorem optimizerTest (n : Nat) (hn : 0<n) (w : Nat → K)
    (dec : ∀ i j, i < j → w j < w i)
    (rs : List Vertex) (es : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (best : List Nat) (p : best.Perm es)
    (optimalOrder : ∀ order : List Nat, order.Perm es → score n w rs order ≤ score n w rs best) :
    (∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
    ∀ r ∈ rs, ((edges r).map (fun i => paint n (best.idxOf i))).Perm [0,1,2] := by
  let u := (w (n-1)+w n)/2
  let v := (w (2*n-1)+w (2*n))/2
  have first := dec (n-1) n (by omega)
  have last := dec (2*n-1) (2*n) (by omega)
  have weak (i j : Nat) (le : i≤j) : w j ≤ w i := by
    by_cases q : i=j
    · grind
    · have := dec i j (by omega); grind
  have mid := weak n (2*n-1) (by omega)
  have gap (x y : K) (lt : y<x) : y<(x+y)/2 ∧ (x+y)/2<x := by
    have := Field.mul_inv_cancel (show (2:K)≠0 by grind)
    grind
  have f : w n < u ∧ u < w (n-1) := gap _ _ first
  have l : w (2*n) < v ∧ v < w (2*n-1) := gap _ _ last
  have h : v<u := by grind
  have sep : ∀ j : Nat, Zone u v ⟨w j,block n j,Level.first⟩ := by
    intro j
    unfold block
    split
    · change u < w j
      have := weak j (n-1) (by omega)
      grind
    · split
      · change v < w j ∧ w j < u
        have := weak n j (by omega)
        have := weak j (2*n-1) (by omega)
        grind
      · change w j < v
        have := weak (2*n) j (by omega)
        grind
  constructor
  · intro yes
    have eq := equivalence n w u v h sep rs es len nd inc distinct
    obtain ⟨order,po,hit⟩ := eq.2.mpr yes
    have lo := optimalOrder order po
    have hi := eq.1 best p
    have top : score n w rs best=ceiling n w := by grind
    have ok := (certificate n w u v h sep _ (allRanks n rs es best len nd inc distinct p)).2.mp top
    intro r hr
    exact extract n best r (ok _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · exact fun ok => ⟨_,ok⟩
end Slots.Graph
#print axioms Slots.Graph.optimizerTest

namespace Slots.Graph
theorem ratioDecrease (c a b : K) (hc : 0<c) (ha : 0<a) (hab : a<b) : c/b<c/a := by
  have hb : 0<b := by grind
  have x := Field.mul_inv_cancel (show a≠0 by grind)
  have y := Field.mul_inv_cancel (show b≠0 by grind)
  have diff : 0<c*(b-a) := OrderedRing.mul_pos hc (by grind)
  have eq : (c/a-c/b)*(a*b)=c*(b-a) := by grind
  have ab := OrderedRing.mul_pos ha hb
  by_cases q : c/b<c/a
  · exact q
  · have r := OrderedRing.mul_nonneg (show 0≤c/b-c/a by grind) (show 0≤a*b by grind)
    grind

def prior (r : Vertex) (j : Nat) := ((edges r).filter fun i => i<j).length
def term (w : Nat → K) (r : Vertex) (j : Nat) :=
  if j ∈ edges r then w j * ((1:K)/2)^prior r j else 0

omit [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem counts (r : Vertex) (h : r.x<r.y ∧ r.y<r.z) :
    prior r r.x=0 ∧ prior r r.y=1 ∧ prior r r.z=2 := by
  simp [prior,edges,h.1,h.2,show r.x<r.z by omega,show ¬r.y<r.x by omega,
    show ¬r.z<r.x by omega,show ¬r.z<r.y by omega]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem sparse (xs : List Nat) (r : Vertex) (w : Nat → K) (d : xs.Nodup)
    (dr : (edges r).Nodup) (sub : ∀ i ∈ edges r, i ∈ xs) :
    (xs.map (term w r)).sum = ((edges r).map (term w r)).sum := by
  let p := fun i => decide (i ∈ edges r)
  have e : (xs.map (term w r)).sum = ((xs.filter p).map (term w r)).sum := by
    clear d sub
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      by_cases h : i ∈ edges r
      · simp [p,h] at ih ⊢
        rw [ih]
      · simp [p,h,term] at ih ⊢
        grind
  rw [e]
  apply permSum
  apply List.Perm.map
  have nd : (xs.filter p).Nodup := List.Pairwise.filter p d
  apply (List.perm_ext_iff_of_nodup nd dr).mpr
  intro i
  simp [p]
  exact sub i

omit [OrderedAdd K] in
theorem rowScore (n : Nat) (r : Vertex) (w : Nat → K)
    (ord : r.x<r.y ∧ r.y<r.z) (sub : ∀ i ∈ edges r, i < 3*n) :
    ((row n w r).map (value Slot.actual)).sum =
    4 * ((List.range (3*n)).map (term w r)).sum := by
  rw [sparse _ _ _ List.nodup_range (by simp [edges]; omega)
    (fun i hi => List.mem_range.mpr (sub i hi))]
  obtain ⟨x,y,z⟩ := counts r ord
  have := Field.mul_inv_cancel (show (2:K)≠0 by grind)
  simp [row,term,edges,x,y,z,value,gain]
  grind

def dcg (n : Nat) (w : Nat → K) (rows : List Vertex) :=
  ((List.range (3*n)).map fun j => w j *
    (rows.map fun r => if j ∈ edges r then ((1:K)/2)^prior r j else 0).sum).sum

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem addRow (n : Nat) (w : Nat → K) (r : Vertex) (rs : List Vertex) :
    dcg n w (r::rs) = ((List.range (3*n)).map (term w r)).sum + dcg n w rs := by
  unfold dcg
  induction List.range (3*n) with
  | nil => simp; grind
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,term] at *
    split <;> grind

omit [OrderedAdd K] in
theorem scoreIdentity (n : Nat) (w : Nat → K) (rs : List Vertex) (g : cubic n rs) :
    ((rs.flatMap (row n w)).map (value Slot.actual)).sum = 4 * dcg n w rs := by
  have sub (r : Vertex) (hr : r ∈ rs) (i : Nat) (hi : i ∈ edges r) : i < 3*n := by
    have := (g.2.2.trans (blocks n)).mem_iff.mp (List.mem_flatMap.mpr ⟨r,hr,hi⟩)
    simpa using this
  have ord := g.2.1
  clear g
  induction rs with
  | nil =>
    unfold dcg
    simp only [List.flatMap_nil,List.map_nil,List.sum_nil]
    induction List.range (3*n) with
    | nil => simp; grind
    | cons i l ih => simp only [List.map_cons,List.sum_cons]; grind
  | cons r rs ih =>
    have a := rowScore n r w (ord r (by simp)) (sub r (by simp))
    have b := ih (fun s hs => sub s (by simp [hs])) (fun s hs => ord s (by simp [hs]))
    rw [List.flatMap_cons,List.map_append,addRow]
    simp only [row,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.sum_cons,List.sum_nil] at a b ⊢
    grind

-- L j represents the denominator at zero-based position j, including its offset.
theorem ratioTest (n : Nat) (hn : 0<n) (L : Nat → K)
    (positive : 0<L 0) (increasing : ∀ i j, i<j → L i<L j)
    (rs : List Vertex) (es : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (best : List Nat) (p : best.Perm es)
    (opt : ∀ order : List Nat, order.Perm es →
      dcg n (fun j => L 0/L j) (rs.map (ranked order)) ≤
      dcg n (fun j => L 0/L j) (rs.map (ranked best))) :
    (∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
    ∀ r ∈ rs, ((edges r).map (fun i => paint n (best.idxOf i))).Perm [0,1,2] := by
  let w := fun j => L 0/L j
  have dec : ∀ i j, i<j → w j<w i := by
    intro i j ij
    apply ratioDecrease _ _ _ positive _ (increasing i j ij)
    by_cases e : i=0
    · exact e.symm ▸ positive
    · have := increasing 0 i (by omega)
      grind
  apply optimizerTest n hn w dec rs es len nd inc distinct best p
  intro order po
  unfold score
  rw [scoreIdentity n w _ (allRanks n rs es order len nd inc distinct po),
      scoreIdentity n w _ (allRanks n rs es best len nd inc distinct p)]
  have h : dcg n w (rs.map (ranked order)) ≤ dcg n w (rs.map (ranked best)) := opt order po
  grind
end Slots.Graph
#print axioms Slots.Graph.scoreIdentity
#print axioms Slots.Graph.ratioTest

namespace Slots.Graph
variable {m : Nat}
def bij (π : Fin m → Fin m) : Prop :=
  (∀ i j, π i = π j → i=j) ∧ ∀ d, ∃ i, π i = d
def ids (π : Fin m → Fin m) := (List.finRange m).map fun i => (π i).val

theorem rangeVal (m : Nat) :
    (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem readRows (rs : List Vertex) :
    (List.finRange rs.length).map rs.get = rs := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem encodeOrder (π : Fin m → Fin m) (b : bij π) : (ids π).Perm (List.range m) := by
  have d : (ids π).Nodup := List.Pairwise.map _ (by
    intro i j ne e
    exact ne (b.1 i j (Fin.ext e))) (List.nodup_finRange m)
  apply (List.perm_ext_iff_of_nodup d List.nodup_range).mpr
  intro i
  simp [ids]
  constructor
  · rintro ⟨j,rfl⟩
    exact (π j).isLt
  · intro hi
    obtain ⟨j,e⟩ := b.2 ⟨i,hi⟩
    exact ⟨j,by rw [e]⟩

theorem decodeOrder (o : List Nat) (p : o.Perm (List.range m)) :
    ∃ π : Fin m → Fin m, bij π ∧ ids π=o := by
  have len : o.length=m := by simpa using p.length_eq
  have d := p.nodup_iff.mpr List.nodup_range
  let π : Fin m → Fin m := fun i => ⟨o[i.val]'(by omega),
    List.mem_range.mp (p.mem_iff.mp (List.getElem_mem _))⟩
  refine ⟨π,⟨?_,?_⟩,?_⟩
  · intro i j e
    have z := congrArg (fun k => o.idxOf k.val) e
    simp only [π,d.idxOf_getElem] at z
    exact Fin.ext z
  · intro i
    have h := List.idxOf_lt_length_of_mem (p.mem_iff.mpr (List.mem_range.mpr i.isLt))
    exact ⟨⟨o.idxOf i.val,by omega⟩,Fin.ext (List.getElem_idxOf h)⟩
  · unfold ids
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    simp [π]

def rel (rs : List Vertex) (d : Fin m) (t : Fin rs.length) : Bool :=
  decide (d.val ∈ edges (rs.get t))

theorem support (rs : List Vertex)
    (inc : (rs.flatMap edges).Perm (List.range m ++ List.range m))
    (distinct : ∀ r ∈ rs, (edges r).Nodup) (d : Fin m) :
    ((List.finRange rs.length).filter (rel rs d)).length=2 := by
  have count (xs : List Vertex) (ok : ∀ r ∈ xs, (edges r).Nodup) :
      (xs.flatMap edges).count d.val =
      (xs.filter fun r => decide (d.val ∈ edges r)).length := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      rw [List.flatMap_cons,List.count_append,(ok r (by simp)).count,
        ih (by intro s hs; exact ok s (by simp [hs])),List.filter_cons]
      by_cases h : d.val ∈ edges r <;> simp [h,Nat.add_comm]
  have e := List.perm_iff_count.mp inc d.val
  rw [count rs distinct,List.count_append,List.nodup_range.count] at e
  simp [d.isLt] at e
  have q := congrArg (fun xs => (xs.filter fun r => decide (d.val ∈ edges r)).length)
    (readRows rs)
  simp only [List.filter_map,List.length_map] at q
  exact q.trans e
#print axioms support

def hits (π : Fin m → Fin m) (r : Vertex) (j : Fin m) :=
  ((List.finRange m).filter fun i => decide (i.val < j.val ∧ (π i).val ∈ edges r)).length

theorem position (π : Fin m → Fin m) (b : bij π) (i : Fin m) :
    (ids π).idxOf (π i).val=i.val := by
  have d := (encodeOrder π b).nodup_iff.mpr List.nodup_range
  have h := d.idxOf_getElem i.val (by simp [ids])
  simpa [ids] using h

theorem relevant (π : Fin m → Fin m) (b : bij π) (r : Vertex) (i : Fin m) :
    i.val ∈ edges (ranked (ids π) r) ↔ (π i).val ∈ edges r := by
  unfold ranked
  rw [(rearranged (rank (ids π) r)).mem_iff]
  change i.val ∈ (edges r).map (fun e => (ids π).idxOf e) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨e,he,eq⟩
    have len : (ids π).length=m := by simp [ids]
    have q := List.getElem_idxOf (xs:=ids π) (x:=e) (by omega)
    have lookup (k : Nat) (hk : k<(ids π).length) :
        (ids π)[k] = (π ⟨k,by omega⟩).val := by simp [ids]
    rw [lookup] at q
    have same : (⟨(ids π).idxOf e,by omega⟩ : Fin m) = i := Fin.ext eq
    rw [same] at q
    rw [q]
    exact he
  · exact fun h => ⟨_,h,position π b i⟩

theorem earlier (π : Fin m → Fin m) (b : bij π) (r : Vertex) (j : Fin m)
    (sub : ∀ i ∈ edges (ranked (ids π) r), i<m)
    (d : (edges (ranked (ids π) r)).Nodup) :
    hits π r j = prior (ranked (ids π) r) j.val := by
  let xs := edges (ranked (ids π) r)
  let p := fun i : Fin m => decide (i.val<j.val ∧ (π i).val ∈ edges r)
  have nd : ((List.finRange m).filter p |>.map Fin.val).Nodup :=
    List.Pairwise.map _ (fun _ _ ne e => ne (Fin.ext e))
      (List.Pairwise.filter p (List.nodup_finRange m))
  have perm : ((List.finRange m).filter p |>.map Fin.val).Perm
      (xs.filter fun i => i<j.val) := by
    apply (List.perm_ext_iff_of_nodup nd (List.Pairwise.filter _ d)).mpr
    intro i
    simp only [List.mem_map,List.mem_filter, p,decide_eq_true_eq]
    constructor
    · rintro ⟨k,⟨_,lt,h⟩,rfl⟩
      exact ⟨(relevant π b r k).mpr h,lt⟩
    · rintro ⟨h,lt⟩
      let k : Fin m := ⟨i,sub i h⟩
      exact ⟨k,⟨by simp,lt,(relevant π b r k).mp h⟩,rfl⟩
  have e := perm.length_eq
  rw [List.length_map] at e
  exact e

def matrixScore (w : Nat → K) (rs : List Vertex) (π : Fin m → Fin m) :=
  ((List.finRange m).map fun j => w j.val *
    ((List.finRange rs.length).map fun t => if rel rs (π j) t then
      ((1:K)/2)^hits π (rs.get t) j else 0).sum).sum

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem sameScore (n : Nat) (w : Nat → K) (rs : List Vertex)
    (len : rs.length=2*n) (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (π : Fin (3*n) → Fin (3*n)) (b : bij π) :
    matrixScore w rs π = dcg n w (rs.map (ranked (ids π))) := by
  have g := allRanks n rs _ _ len List.nodup_range inc distinct (encodeOrder π b)
  unfold matrixScore dcg
  rw [← rangeVal,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  apply congrArg (fun a => w j.val*a)
  apply congrArg List.sum
  rw [List.map_map]
  conv => rhs; arg 2; rw [← readRows rs]
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  let r := rs.get t
  have hr : ranked (ids π) r ∈ rs.map (ranked (ids π)) :=
    List.mem_map.mpr ⟨r,List.get_mem _ _,rfl⟩
  have ord := g.2.1 _ hr
  have h := earlier π b r j (by
    intro i hi
    have := (g.2.2.trans (blocks n)).mem_iff.mp (List.mem_flatMap.mpr ⟨_,hr,hi⟩)
    simpa using this) (by simp [edges]; omega)
  simp only [Function.comp_apply,rel,decide_eq_true_eq,relevant π b,h,r] at *

theorem matrixTest (n : Nat) (hn : 0<n) (L : Nat → K)
    (positive : 0<L 0) (increasing : ∀ i j, i<j → L i<L j)
    (rs : List Vertex) (len : rs.length=2*n)
    (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (π : Fin (3*n) → Fin (3*n)) (b : bij π)
    (opt : ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
      matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) :
    (∀ d : Fin (3*n), ((List.finRange rs.length).filter (rel rs d)).length = 2) ∧
    ((∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
      ∀ r ∈ rs, ((edges r).map (fun i => paint n ((ids π).idxOf i))).Perm [0,1,2]) := by
  refine ⟨support rs inc distinct,?_⟩
  apply ratioTest n hn L positive increasing rs _ len List.nodup_range inc distinct
    (ids π) (encodeOrder π b)
  intro order perm
  obtain ⟨σ,bs,rfl⟩ := decodeOrder order perm
  rw [← sameScore n _ rs len inc distinct σ bs,← sameScore n _ rs len inc distinct π b]
  exact opt σ bs
end Slots.Graph
#print axioms Slots.Graph.sameScore
#print axioms Slots.Graph.matrixTest

-- Encoding definitions from Boundless.Problems.Reserve.MachineModel and
-- Boundless.Problems.Curated.IdealAlphaDcgRowSupportTwo.
namespace Slots.Graph.Wire
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]
def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega
def encodeList : List (List Bool) → List Bool
  | [] => [false]
  | x :: xs => true :: pair x (encodeList xs)
def encodeRanking {m : Nat} (π : Fin m → Fin m) : List Bool :=
  (List.finRange m).flatMap fun j => encodeNat (π j).val

def input (m : Nat) (rs : List Vertex) :=
  pair (pair (encodeNat m) (encodeNat rs.length))
    (encodeList ((List.finRange m).map fun d => (List.finRange rs.length).map (rel rs d)))

def readUnary : List Bool → Nat → List Nat
  | [],_ => []
  | true::xs,k => readUnary xs (k+1)
  | false::xs,k => k::readUnary xs 0

theorem readOne (n k : Nat) (xs : List Bool) :
    readUnary (encodeNat n ++ xs) k = (k+n)::readUnary xs 0 := by
  induction n generalizing k with
  | zero => simp [encodeNat,readUnary]
  | succ n ih =>
    unfold encodeNat at *
    rw [List.replicate_succ,List.cons_append,List.cons_append,readUnary,ih]
    congr 1
    omega

theorem readAll (o : List Nat) :
    readUnary (o.flatMap encodeNat) 0 = o := by
  induction o with
  | nil => rfl
  | cons i o ih => rw [List.flatMap_cons,readOne,ih,Nat.zero_add]

theorem wire {m : Nat} (π : Fin m → Fin m) :
    encodeRanking π = (ids π).flatMap encodeNat := by
  rw [ids,List.flatMap_map]
  rfl

theorem outSize {m : Nat} (π : Fin m → Fin m) (b : bij π) :
    2*(encodeRanking π).length=m*(m+1) := by
  rw [wire,((encodeOrder π b).flatMap_right encodeNat).length_eq]
  clear π b
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append]
    simp [encodeNat] at *
    grind

theorem inSize (m : Nat) (rs : List Vertex) :
    (input m rs).length = 4*m+2*rs.length+10+m*(2*rs.length+2) := by
  have rows (ds : List (Fin m)) :
      (encodeList (ds.map fun d => (List.finRange rs.length).map (rel rs d))).length =
        1+ds.length*(2*rs.length+2) := by
    induction ds with
    | nil => simp [encodeList]
    | cons d ds ih =>
      rw [List.map_cons,encodeList]
      simp only [pair,List.length_cons,List.length_append,List.length_replicate,
        List.length_map,List.length_finRange,ih,List.length_nil]
      grind
  unfold input
  simp only [pair,List.length_append,List.length_replicate,rows,List.length_finRange,
    encodeNat,List.length_cons,List.length_nil]
  omega

theorem prefixCode (a b : Nat) (xs ys : List Bool)
    (e : encodeNat a ++ xs = encodeNat b ++ ys) : a=b ∧ xs=ys := by
  unfold encodeNat at e
  induction a generalizing b with
  | zero => cases b <;> simp [List.replicate_succ] at e ⊢; exact e
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at e
    | succ b =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := ih b e.2
      simp

theorem uniquePair (a b c d : List Bool) (e : pair a b=pair c d) : a=c ∧ b=d := by
  have q := prefixCode a.length c.length (a++b) (c++d) (by
    unfold pair at e
    simpa only [encodeNat,List.append_assoc] using e)
  have z := congrArg (List.take a.length) q.2
  rw [List.take_left,q.1,List.take_left] at z
  subst c
  exact ⟨rfl,List.append_cancel_left q.2⟩

def valBits : List Bool → Nat
  | [] => 0
  | i::is => (if i then 1 else 0)+2*valBits is

theorem readBits (n : Nat) : valBits (binary n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [binary,valBits]
    | succ n =>
      rw [binary,valBits,ih _ (by omega)]
      simp only [beq_iff_eq]
      split <;> omega

def bitLang (f : List Bool → List Bool) (z : List Bool) : Prop :=
  ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

theorem query (f : List Bool → List Bool) (oracle : List Bool → Bool)
    (spec : ∀ z, oracle z=true ↔ bitLang f z) (x : List Bool) (i : Nat) :
    oracle (pair x (binary i)) = (f x).getD i false := by
  apply Bool.eq_iff_iff.mpr
  rw [spec]
  constructor
  · rintro ⟨y,j,e,h⟩
    obtain ⟨rfl,p⟩ := uniquePair _ _ _ _ e
    have eq := congrArg valBits p
    rw [readBits,readBits] at eq
    exact eq.symm ▸ h
  · exact fun h => ⟨x,i,rfl,h⟩

def recover (oracle : List Bool → Bool) (x : List Bool) (m : Nat) :=
  (List.range (m*(m+1)/2)).map fun i => oracle (pair x (binary i))

theorem recoverEq (f : List Bool → List Bool) (oracle : List Bool → Bool)
    (spec : ∀ z, oracle z=true ↔ bitLang f z) (x : List Bool)
    {m : Nat} (π : Fin m → Fin m) (b : bij π) (h : f x=encodeRanking π) :
    recover oracle x m = encodeRanking π := by
  have len := outSize π b
  apply List.ext_getElem (by simp [recover]; omega)
  intro i hi hj
  unfold recover at *
  rw [List.getElem_map,List.getElem_range,query f oracle spec,h]
  simp [List.getD,hj]

def checkOutput (n : Nat) (rs : List Vertex) (bs : List Bool) : Bool :=
  let order := readUnary bs 0
  rs.all fun r => ((edges r).map fun e => paint n (order.idxOf e)).isPerm [0,1,2]

def test (n : Nat) (rs : List Vertex) (oracle : List Bool → Bool) : Bool :=
  checkOutput n rs (recover oracle (input (3*n) rs) (3*n))

theorem binaryBound (i : Nat) : (binary i).length ≤ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simp [binary]
    | succ i =>
      rw [binary,List.length_cons]
      have := ih ((i+1)/2) (by omega)
      omega

theorem queryBounds (n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let m := 3*n
    let x := input m rs
    m*(m+1)/2 ≤ x.length ∧
      ∀ i < m*(m+1)/2, (pair x (binary i)).length ≤ 3*x.length := by
  have h : 3*n*(3*n+1) ≤ 2*(input (3*n) rs).length := by
    rw [inSize,len]
    have : 0 ≤ n*n := Nat.zero_le _
    grind
  dsimp only
  constructor
  · omega
  · intro i hi
    have := binaryBound i
    simp only [pair,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega

theorem oracleTest (n : Nat) (hn : 0<n) (L : Nat → K)
    (positive : 0<L 0) (increasing : ∀ i j, i<j → L i<L j)
    (rs : List Vertex) (len : rs.length=2*n)
    (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (f : List Bool → List Bool) (oracle : List Bool → Bool)
    (spec : ∀ z, oracle z=true ↔ bitLang f z)
    (sol : ∃ π : Fin (3*n) → Fin (3*n), bij π ∧
      f (input (3*n) rs) = encodeRanking π ∧
      ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
        matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) :
    test n rs oracle = true ↔
      ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2] := by
  obtain ⟨π,b,out,opt⟩ := sol
  rw [test,recoverEq f oracle spec _ π b out,wire,checkOutput]
  simp only [readAll,List.all_eq_true,List.isPerm_iff]
  exact (matrixTest n hn L positive increasing rs len inc distinct π b opt).2.symm
end Slots.Graph.Wire
#print axioms Slots.Graph.Wire.queryBounds
#print axioms Slots.Graph.Wire.oracleTest

namespace Slots.Graph.Wire
-- K4 with pairs of opposite edges (0,1), (2,3), (4,5).
private def tetra : List Vertex := [⟨0,2,4⟩,⟨0,3,5⟩,⟨1,2,5⟩,⟨1,3,4⟩]
example : checkOutput 2 tetra ([0,1,2,3,4,5].flatMap encodeNat) = true := by decide +kernel
example : checkOutput 2 tetra ([0,2,1,3,4,5].flatMap encodeNat) = false := by decide +kernel
example : (input 6 tetra).length = 102 := by decide +kernel
end Slots.Graph.Wire

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel

-- Retain the machine's own fuel on every bit query, including negative answers.
def answer {q : Nat} (t : Table q) (c k : Nat) (z : List Bool) :=
  run t (fun _ => false) (polyBound c k z.length) 0 (initTape z)

theorem encEq (i : Nat) : Wire.binary i = binary i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => rw [Wire.binary,binary]
    | succ n => rw [Wire.binary,binary,ih _ (by omega)]

theorem bits (f : List Bool → List Bool) (h : FP f) :
    ∃ (c k q : Nat) (t : Table q), ∀ z, answer t c k z=true ↔ Wire.bitLang f z := by
  obtain ⟨c,k,q,t,spec⟩ := h.2.2
  refine ⟨c,k,q,t,?_⟩
  intro z
  have e : Wire.bitLang f z ↔ bitLang f z := by
    simp only [Wire.bitLang,bitLang,encEq,Wire.pair,pair]
  rw [e,spec]
  simp [answer]

def queries (x : List Bool) (m : Nat) :=
  (List.range (m*(m+1)/2)).map fun i => pair x (binary i)

theorem prepare (oracle : List Bool → Bool) (x : List Bool) (m : Nat) :
    (queries x m).map oracle = Wire.recover oracle x m := by
  simp only [queries,Wire.recover,Wire.pair,pair,encEq,List.map_map,Function.comp_def]

theorem fuelSum (zs : List (List Bool)) (c k N : Nat)
    (h : ∀ z ∈ zs, z.length ≤ 3*N) :
    (zs.map fun z => polyBound c k z.length).sum ≤ zs.length * polyBound c k (3*N) := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have hz := h z (by simp)
    have hr := ih (fun a ha => h a (by simp [ha]))
    have sub : polyBound c k z.length ≤ polyBound c k (3*N) :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def batchFuel (zs : List (List Bool)) (c k : Nat) :=
  (zs.map fun z => polyBound c k z.length).sum

theorem polynomial (n : Nat) (rs : List Vertex) (len : rs.length=2*n) (c k : Nat) :
    let x := Wire.input (3*n) rs
    batchFuel (queries x (3*n)) c k ≤ polyBound (c*3^k) (k+1) x.length := by
  let x := Wire.input (3*n) rs
  let N := x.length
  let zs := queries x (3*n)
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have num : zs.length ≤ N := by
    rw [show zs = queries x (3*n) by rfl,queries,List.length_map,List.length_range]
    exact count
  have h : ∀ z ∈ zs, z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have s := size i (List.mem_range.mp hi)
    rw [encEq] at s
    exact s
  have p : polyBound c k (3*N) ≤ c*(3*(N+1))^k :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
  have a := Nat.mul_le_mul (show zs.length≤N+1 by omega) p
  have e : (N+1)*(c*(3*(N+1))^k) = polyBound (c*3^k) (k+1) N := by
    rw [Nat.mul_pow,polyBound,Nat.pow_succ]
    grind
  rw [e] at a
  exact Nat.le_trans (fuelSum zs c k N h) a

def batchTest {q : Nat} (t : Table q) (c k n : Nat) (rs : List Vertex) :=
  Wire.checkOutput n rs ((queries (Wire.input (3*n) rs) (3*n)).map (answer t c k))

theorem fpBatch (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      batchFuel (queries x (3*n)) c k ≤ polyBound (c*3^k) (k+1) x.length ∧
      (batchTest t c k n rs = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,spec⟩ := bits f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  refine ⟨polynomial n rs len c k,?_⟩
  rw [batchTest,prepare]
  exact Wire.oracleTest n hn L pos incL rs len inc dist f _ spec sol
end Slots.Graph.Machine
#print axioms Slots.Graph.Machine.fpBatch

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def counted (t : Table q) : Nat → Fin (q+1) → Tape → Bool × Nat
  | 0,_,_ => (false,0)
  | fuel+1,s,tape =>
    match t s tape.right.head?.join false with
    | .accept => (true,1)
    | .reject => (false,1)
    | .step next write dir =>
      let a := counted t fuel next (move tape write dir)
      (a.1,a.2+1)

theorem countedSpec (t : Table q) (fuel : Nat) (s : Fin (q+1)) (tape : Tape) :
    (counted t fuel s tape).1 = run t (fun _ => false) fuel s tape ∧
    (counted t fuel s tape).2 ≤ fuel := by
  induction fuel generalizing s tape with
  | zero => simp [counted,run]
  | succ n ih =>
    rw [counted,run]
    cases t s tape.right.head?.join false with
    | accept => simp
    | reject => simp
    | step next write dir =>
      obtain ⟨a,b⟩ := ih next (move tape write dir)
      exact ⟨a,Nat.succ_le_succ b⟩

def execute (t : Table q) (c k : Nat) : List (List Bool) → List Bool × Nat
  | [] => ([],0)
  | z::zs =>
    let a := counted t (polyBound c k z.length) 0 (initTape z)
    let r := execute t c k zs
    (a.1::r.1,a.2+r.2)

theorem execution (t : Table q) (c k : Nat) (zs : List (List Bool)) :
    (execute t c k zs).1 = zs.map (answer t c k) ∧
    (execute t c k zs).2 ≤ batchFuel zs c k := by
  induction zs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons z zs ih =>
    obtain ⟨a,b⟩ := countedSpec t (polyBound c k z.length) 0 (initTape z)
    simp only [execute,List.map_cons,answer,a,ih.1,batchFuel,List.sum_cons]
    exact ⟨True.intro,Nat.add_le_add b ih.2⟩

theorem steps (t : Table q) (c k n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let x := Wire.input (3*n) rs
    let result := execute t c k (queries x (3*n))
    Wire.checkOutput n rs result.1 = batchTest t c k n rs ∧
    result.2 ≤ polyBound (c*3^k) (k+1) x.length := by
  have r := execution t c k (queries (Wire.input (3*n) rs) (3*n))
  exact ⟨congrArg (Wire.checkOutput n rs) r.1,Nat.le_trans r.2 (polynomial n rs len c k)⟩
end Slots.Graph.Machine
#print axioms Slots.Graph.Machine.steps

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def span (t : Tape) := t.left.length + t.right.length

theorem moveSpan (t : Tape) (w : Cell) (dir : Bool) :
    span (move t w dir) ≤ span t + 2 := by
  cases dir <;> simp [move,span] <;> omega

def finishTape (t : Table q) : Nat → Fin (q+1) → Tape → Tape
  | 0,_,tape => tape
  | fuel+1,s,tape =>
    match t s tape.right.head?.join false with
    | .accept | .reject => tape
    | .step next write dir => finishTape t fuel next (move tape write dir)

theorem finishBound (t : Table q) (fuel : Nat) (s : Fin (q+1)) (tape : Tape) :
    span (finishTape t fuel s tape) ≤ span tape + 2*(counted t fuel s tape).2 := by
  induction fuel generalizing s tape with
  | zero => simp [finishTape,counted]
  | succ n ih =>
    rw [finishTape,counted]
    cases t s tape.right.head?.join false with
    | accept => simp
    | reject => simp
    | step next w dir =>
      have := ih next (move tape w dir)
      have := moveSpan tape w dir
      simp only
      omega

-- Count emitted query bits, tape initialization cells, transition lookups,
-- and a full traversal of both stored halves at the end of each run.
def visits (t : Table q) (c k : Nat) : List (List Bool) → Nat
  | [] => 0
  | z::zs =>
    let fuel := polyBound c k z.length
    2*z.length + (counted t fuel 0 (initTape z)).2 +
      span (finishTape t fuel 0 (initTape z)) + visits t c k zs

theorem visitsBound (t : Table q) (c k N : Nat) (zs : List (List Bool))
    (h : ∀ z ∈ zs, z.length ≤ 3*N) :
    visits t c k zs ≤ 9*N*zs.length + 3*(execute t c k zs).2 := by
  induction zs with
  | nil => simp [visits,execute]
  | cons z zs ih =>
    have a := h z (by simp)
    have b := ih (fun i hi => h i (by simp [hi]))
    have d := finishBound t (polyBound c k z.length) 0 (initTape z)
    rw [show span (initTape z) = z.length by simp [span,initTape]] at d
    simp only [visits,execute,List.length_cons,Nat.mul_succ]
    omega

-- Seek the first matching unary document ID directly in the bit string.
def seek (e : Nat) : List Bool → Nat → Nat × Nat
  | [],_ => (0,0)
  | true::xs,k =>
    let r := seek e xs (k+1)
    (r.1,r.2+1)
  | false::xs,k =>
    if k=e then (0,1) else
      let r := seek e xs 0
      (r.1+1,r.2+1)

theorem seekSpec (e : Nat) (bs : List Bool) (k : Nat) :
    (seek e bs k).1 = (Wire.readUnary bs k).idxOf e ∧ (seek e bs k).2 ≤ bs.length := by
  induction bs generalizing k with
  | nil => simp [seek,Wire.readUnary]
  | cons a bs ih =>
    cases a with
    | true =>
      obtain ⟨x,y⟩ := ih (k+1)
      exact ⟨x,Nat.succ_le_succ y⟩
    | false =>
      obtain ⟨x,y⟩ := ih 0
      by_cases h : k=e
      · simp [seek,Wire.readUnary,h]
      · simp [seek,Wire.readUnary,h,List.idxOf_cons,x,y]

def scan (n : Nat) (bs : List Bool) : List Vertex → Bool × Nat
  | [] => (true,0)
  | r::rs =>
    let a := seek r.x bs 0
    let b := seek r.y bs 0
    let c := seek r.z bs 0
    let tail := scan n bs rs
    (([paint n a.1,paint n b.1,paint n c.1].isPerm [0,1,2]) && tail.1,
      a.2+b.2+c.2+tail.2)

theorem scanSpec (n : Nat) (bs : List Bool) (rs : List Vertex) :
    (scan n bs rs).1 = Wire.checkOutput n rs bs ∧
    (scan n bs rs).2 ≤ 3*bs.length*rs.length := by
  induction rs with
  | nil => simp [scan,Wire.checkOutput]
  | cons r rs ih =>
    obtain ⟨a,ha⟩ := seekSpec r.x bs 0
    obtain ⟨b,hb⟩ := seekSpec r.y bs 0
    obtain ⟨c,hc⟩ := seekSpec r.z bs 0
    constructor
    · simp only [scan,a,b,c,ih.1,Wire.checkOutput,List.all_cons,edges,List.map_cons,List.map_nil]
    · simp only [scan,List.length_cons,Nat.mul_succ]
      omega

def audited (t : Table q) (c k n : Nat) (rs : List Vertex) : Bool × Nat :=
  let zs := queries (Wire.input (3*n) rs) (3*n)
  let out := scan n (execute t c k zs).1 rs
  (out.1,visits t c k zs + out.2)

theorem auditedBound (t : Table q) (c k n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let N := (Wire.input (3*n) rs).length
    (audited t c k n rs).1 = batchTest t c k n rs ∧
    (audited t c k n rs).2 ≤ 12*N*N + 3*polyBound (c*3^k) (k+1) N := by
  let x := Wire.input (3*n) rs
  let N := x.length
  let zs := queries x (3*n)
  let bs := (execute t c k zs).1
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have num : zs.length ≤ N := by
    unfold zs queries
    rw [List.length_map,List.length_range]
    exact count
  have h : ∀ z ∈ zs, z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have s := size i (List.mem_range.mp hi)
    rw [encEq] at s
    exact s
  have r : rs.length ≤ N := by
    unfold N x
    rw [Wire.inSize]
    omega
  have l : bs.length ≤ N := by
    unfold bs
    rw [(execution t c k zs).1,List.length_map]
    exact num
  have a := scanSpec n bs rs
  have b := steps t c k n rs len
  refine ⟨a.1.trans b.1,?_⟩
  have d := visitsBound t c k N zs h
  have u := Nat.mul_le_mul_left (9*N) num
  have v := Nat.mul_le_mul (Nat.mul_le_mul_left 3 l) r
  have eq : 12*N*N = 9*N*N+3*N*N := by grind
  change visits t c k zs + (scan n bs rs).2 ≤ 12*N*N+3*polyBound (c*3^k) (k+1) N
  have step : (execute t c k zs).2 ≤ polyBound (c*3^k) (k+1) N := b.2
  omega
end Slots.Graph.Machine
#print axioms Slots.Graph.Machine.auditedBound

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
theorem combine (N c k : Nat) :
    12*N*N+3*polyBound (c*3^k) (k+1) N ≤ polyBound (12+3*(c*3^k)) (k+2) N := by
  have p : 1≤(N+1)^k := Nat.one_le_pow k (N+1) (by omega)
  have a : N*N ≤ (N+1)^(k+2) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.mul_le_mul (by have := Nat.mul_le_mul_right (N+1) p; omega) (by omega)
  have b : (N+1)^(k+1) ≤ (N+1)^(k+2) := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  have u := Nat.mul_le_mul_left 12 a
  have v := Nat.mul_le_mul_left (3*(c*3^k)) b
  unfold polyBound
  grind

theorem fpScans (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let N := (Wire.input (3*n) rs).length
      (audited t c k n rs).2 ≤ polyBound (12+3*(c*3^k)) (k+2) N ∧
      ((audited t c k n rs).1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpBatch (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  have a := auditedBound t c k n rs len
  have b := h n hn L pos incL rs len inc dist sol
  refine ⟨Nat.le_trans a.2 (combine _ c k),?_⟩
  rw [a.1]
  exact b.2
end Slots.Graph.Machine
#print axioms Slots.Graph.Machine.fpScans

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def frame (L R : List Cell) (a : Tape) : Tape := ⟨a.left ++ L,a.right ++ R⟩
def padded (z : List Bool) (f : Nat) : Tape :=
  ⟨List.replicate (f+1) none, z.map some ++ List.replicate (f+1) none⟩

def agrees (f : Nat) (a b : List Cell) :=
  ∀ i, i < f → a[i]?.join = b[i]?.join

theorem tails {f : Nat} {a b : List Cell} (h : agrees (f+1) a b) :
    agrees f a.tail b.tail := by
  intro i hi
  simpa [List.getElem?_tail,Nat.add_comm] using h (i+1) (by omega)

theorem heads {f : Nat} {a b : List Cell} (h : agrees (f+1) a b) :
    a.head?.join = b.head?.join := by
  have e := h 0 (by omega)
  cases a <;> cases b <;> exact e

theorem pushCell {f : Nat} {a b : List Cell} (h : agrees f a b) (x : Cell) :
    agrees f (x::a) (x::b) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => simpa using h i (by omega)

theorem localRun (t : Table q) (f : Nat) (s : Fin (q+1)) (a b : Tape)
    (l : agrees f a.left b.left) (r : agrees f a.right b.right) :
    counted t f s a = counted t f s b := by
  induction f generalizing a b s with
  | zero => rfl
  | succ f ih =>
    rw [counted,counted,heads r]
    cases t s b.right.head?.join false with
    | accept | reject => rfl
    | step next w dir =>
      have h : counted t f next (move a w dir) = counted t f next (move b w dir) := by
        cases dir
        · apply ih
          · exact tails l
          simp only [move, Bool.false_eq_true,ite_false,heads l]
          exact pushCell (pushCell (tails r) w) _
        apply ih
        · exact pushCell (f:=f) (fun i hi => l i (by omega)) w
        exact tails r
      simp only [h]

theorem blankPad (f : Nat) (xs outside : List Cell) :
    agrees f xs ((xs ++ List.replicate (f+1) none) ++ outside) := by
  intro i hi
  rw [List.getElem?_append_left (by simp; omega)]
  by_cases e : i < xs.length
  · rw [List.getElem?_append_left e]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega)]
  simp [show i-xs.length < f+1 by omega]

theorem frameCount (t : Table q) (f : Nat) (z : List Bool) (L R : List Cell) :
    counted t f 0 (frame L R (padded z f)) = counted t f 0 (initTape z) := by
  symm
  exact localRun t f 0 _ _ (blankPad f [] L) (blankPad f (z.map some) R)

theorem frameFinish (t : Table q) (f : Nat) (s : Fin (q+1)) (a : Tape)
    (l : f < a.left.length) (r : f < a.right.length) (L R : List Cell) :
    ∃ b : Tape, finishTape t f s (frame L R a) = frame L R b ∧
      span b = span a ∧ 0 < b.left.length ∧ 0 < b.right.length := by
  induction f generalizing s a with
  | zero => exact ⟨a,rfl,rfl,l,r⟩
  | succ f ih =>
    rw [finishTape]
    cases t s (frame L R a).right.head?.join false with
    | accept | reject => exact ⟨a,rfl,rfl,by omega,by omega⟩
    | step next w dir =>
      obtain ⟨_ | ⟨x,xs⟩,_ | ⟨y,ys⟩⟩ := a <;> simp at l r
      have a := ih next (move ⟨x::xs,y::ys⟩ w dir)
        (by cases dir <;> simp [move] <;> omega) (by cases dir <;> simp [move] <;> omega)
      obtain ⟨b,e,u,v,h⟩ := a
      cases dir <;> exact ⟨b,e,by simp [span,move] at u ⊢; omega,v,h⟩

def wipe (dir : Bool) : Nat → Tape → Tape
  | 0,a => a
  | n+1,a => wipe dir n (move a none dir)

theorem leftSweep (xs ys L R : List Cell) (c : Cell) :
    ∃ d : Cell, wipe false xs.length (frame L R ⟨xs,c::ys⟩) =
      frame L R ⟨[],d::(List.replicate xs.length none ++ ys)⟩ := by
  induction xs generalizing ys c with
  | nil => exact ⟨c,rfl⟩
  | cons x xs ih =>
    obtain ⟨d,e⟩ := ih (none::ys) x
    refine ⟨d,?_⟩
    rw [List.length_cons,wipe]
    rw [List.replicate_succ',List.append_assoc]
    exact e

theorem rightSweep (xs ys L R : List Cell) (c : Cell) :
    ∃ d : Cell, wipe true ys.length (frame L R ⟨xs,c::ys⟩) =
      frame L R ⟨List.replicate ys.length none ++ xs,[d]⟩ := by
  induction ys generalizing xs c with
  | nil => exact ⟨c,rfl⟩
  | cons y ys ih =>
    obtain ⟨d,e⟩ := ih (none::xs) y
    refine ⟨d,?_⟩
    rw [List.length_cons,wipe,List.replicate_succ',List.append_assoc]
    exact e

def clean (offset width : Nat) (a : Tape) :=
  wipe false (width-1) (wipe true (width-1) (wipe false offset a))

theorem reset (xs ys L R : List Cell) (c : Cell) (n : Nat)
    (size : xs.length + ys.length = n+1) :
    clean xs.length (n+2) (frame L R ⟨xs,c::ys⟩) =
      frame L R ⟨[],List.replicate (n+2) none⟩ := by
  obtain ⟨d,e⟩ := leftSweep xs ys L R c
  obtain ⟨z,h⟩ := rightSweep [] (List.replicate xs.length none ++ ys) L R d
  rw [List.length_append,List.length_replicate,size,List.append_nil] at h
  unfold clean
  rw [e,show n+2-1=n+1 by omega,h]
  have back (m : Nat) (tail : List Cell) (a : Cell) :
      wipe false (m+1) (frame L R ⟨List.replicate (m+1) none,a::tail⟩) =
      frame L R ⟨[],List.replicate (m+2) none ++ tail⟩ := by
    induction m generalizing tail a with
    | zero => rfl
    | succ m ih =>
      rw [wipe,List.replicate_succ (n:=m+1),List.replicate_succ' (n:=m+2),List.append_assoc]
      exact ih (none::tail) none
  simpa using back n [] z

theorem reusable (t : Table q) (f : Nat) (z : List Bool) (L R : List Cell) :
    let a := frame L R (padded z f)
    let width := z.length + 2*f + 2
    counted t f 0 a = counted t f 0 (initTape z) ∧
    ∃ offset < width, offset + 2*(width-1) ≤ 3*(width-1) ∧
      clean offset width (finishTape t f 0 a) =
        frame L R ⟨[],List.replicate width none⟩ := by
  refine ⟨frameCount t f z L R,?_⟩
  obtain ⟨⟨xs,ys⟩,e,s,l,r⟩ := frameFinish t f 0 (padded z f)
    (by simp [padded]) (by simp [padded]; omega) L R
  cases ys with
  | nil => simp at r
  | cons y ys =>
    simp [span,padded] at s
    exact ⟨xs.length,by omega,by omega,by rw [e]; exact reset xs ys L R y _ (by omega)⟩
#print axioms reusable
end Slots.Graph.Machine

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def resetCost (t : Table q) (f : Nat) (z : List Bool) (L R : List Cell) :=
  let last := finishTape t f 0 (frame L R (padded z f))
  (last.left.length - L.length) + 2*(z.length+2*f+1)

theorem resetCostSpec (t : Table q) (f : Nat) (z : List Bool) (L R : List Cell) :
    let last := finishTape t f 0 (frame L R (padded z f))
    let width := z.length+2*f+2
    resetCost t f z L R ≤ 3*(width-1) ∧
    clean (last.left.length-L.length) width last = frame L R ⟨[],List.replicate width none⟩ := by
  obtain ⟨⟨xs,ys⟩,e,s,l,r⟩ := frameFinish t f 0 (padded z f)
    (by simp [padded]) (by simp [padded]; omega) L R
  cases ys with
  | nil => simp at r
  | cons y ys =>
    simp [span,padded] at s
    intro last width
    have off : last.left.length-L.length = xs.length := by
      unfold last; rw [e]; simp [frame]
    constructor
    · change last.left.length-L.length + 2*(z.length+2*f+1) ≤ _
      unfold width; omega
    rw [off]
    unfold last width
    rw [e]
    exact reset xs ys L R y _ (by omega)

def resets (t : Table q) (c k : Nat) (zs : List (List Bool)) (L R : List Cell) :=
  (zs.map fun z => resetCost t (polyBound c k z.length) z L R).sum

theorem resetSum (t : Table q) (c k N : Nat) (zs : List (List Bool)) (L R : List Cell)
    (h : ∀ z ∈ zs, z.length ≤ 3*N) :
    resets t c k zs L R ≤ (9*N+3)*zs.length + 6*batchFuel zs c k := by
  induction zs with
  | nil => simp [resets,batchFuel]
  | cons z zs ih =>
    specialize ih (fun x hx => h x (by simp [hx]))
    have := h z (by simp)
    have := (resetCostSpec t (polyBound c k z.length) z L R).1
    simp only [resets,batchFuel,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

theorem withReset (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    (audited t c k n rs).2 + resets t c k (queries x (3*n)) L R ≤
      21*N*N + 3*N + 9*polyBound (c*3^k) (k+1) N := by
  intro x N
  let zs := queries x (3*n)
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have num : zs.length ≤ N := by
    unfold zs queries
    rw [List.length_map,List.length_range]
    exact count
  have h : ∀ z ∈ zs, z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have s := size i (List.mem_range.mp hi)
    rw [encEq] at s
    exact s
  have a := (auditedBound t c k n rs len).2
  have b := resetSum t c k N zs L R h
  have d := Nat.mul_le_mul_left (9*N+3) num
  have e := polynomial n rs len c k
  change batchFuel zs c k ≤ polyBound (c*3^k) (k+1) N at e
  change (audited t c k n rs).2 ≤ 12*N*N + 3*polyBound (c*3^k) (k+1) N at a
  change (audited t c k n rs).2 + resets t c k zs L R ≤ _
  grind
#print axioms resetCostSpec
#print axioms withReset
end Slots.Graph.Machine

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def loadBits : List Bool → Tape → Tape
  | [],a => a
  | x::xs,a =>
    let b := loadBits xs (move a (some x) true)
    move b b.right.head?.join false

def blank (N : Nat) (L R : List Cell) : Tape :=
  frame L R ⟨[],List.replicate N none⟩

def stage (f : Nat) (z : List Bool) (a : Tape) :=
  loadBits z (wipe true (f+1) a)

theorem loadSpec (z : List Bool) (L R : List Cell) (c : Cell) :
    loadBits z ⟨L,List.replicate z.length none ++ c::R⟩ =
      ⟨L,z.map some ++ c::R⟩ := by
  induction z generalizing L with
  | nil => rfl
  | cons x xs ih =>
    rw [loadBits,List.length_cons,List.replicate_succ]
    simp only [move,ite_true,List.cons_append,List.tail_cons,ih]
    cases xs <;> rfl

theorem shiftBlank (k m : Nat) (L R : List Cell) :
    wipe true k (blank (k+m) L R) =
      ⟨List.replicate k none ++ L,List.replicate m none ++ R⟩ := by
  induction k generalizing L with
  | zero => simp [wipe,blank,frame]
  | succ k ih =>
    rw [Nat.succ_add,wipe]
    have h := ih (none::L)
    rw [List.replicate_succ' (n:=k),List.append_assoc]
    unfold blank frame at *
    rw [List.replicate_succ]
    exact h

def width (f : Nat) (z : List Bool) := z.length+2*f+2

theorem copies (m n : Nat) : List.replicate (m+n) (none : Cell) =
    List.replicate m none ++ List.replicate n none := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem stageSpec (f : Nat) (z : List Bool) (L R : List Cell) :
    stage f z (blank (width f z) L R) = frame L R (padded z f) := by
  unfold stage
  rw [show width f z = f+1+(z.length+(f+1)) by unfold width; omega,shiftBlank,
      copies z.length (f+1),List.append_assoc,List.replicate_succ (n:=f)]
  simp only [List.cons_append]
  rw [loadSpec]
  simp [frame,padded,List.replicate_succ]

-- Track the head displacement alongside the simulated transition.
def drive (t : Table q) : Nat → Fin (q+1) → Tape → Nat → Bool × Tape × Nat × Nat
  | 0,_,a,i => (false,a,i,0)
  | f+1,s,a,i =>
    match t s a.right.head?.join false with
    | .accept => (true,a,i,1)
    | .reject => (false,a,i,1)
    | .step next w dir =>
      let b := drive t f next (move a w dir) (if dir then i+1 else i-1)
      (b.1,b.2.1,b.2.2.1,b.2.2.2+1)

theorem driveSpec (t : Table q) (f : Nat) (s : Fin (q+1)) (a : Tape) (i base : Nat)
    (pos : f < i) (eq : a.left.length = base+i) :
    let b := drive t f s a i
    (b.1,b.2.2.2) = counted t f s a ∧ b.2.1 = finishTape t f s a ∧
    b.2.2.1 = b.2.1.left.length-base := by
  induction f generalizing s a i with
  | zero => simp [drive,counted,finishTape]; omega
  | succ f ih =>
    simp only [drive,counted,finishTape]
    cases t s a.right.head?.join false with
    | accept | reject => simp; omega
    | step next w dir =>
      obtain ⟨u,v,h⟩ := ih next (move a w dir) (if dir then i+1 else i-1)
        (by split <;> omega) (by cases dir <;> simp [move] <;> omega)
      simp only
      rw [← u]
      exact ⟨rfl,v,h⟩

def cycleTape (t : Table q) (f : Nat) (z : List Bool) (a : Tape) : Bool × Tape × Nat :=
  let b := drive t f 0 (stage f z a) (f+1)
  let i := b.2.2.1
  (b.1,clean i (width f z) b.2.1,
    f+1+2*z.length+b.2.2.2+i+2*(width f z-1))

theorem cycleExact (t : Table q) (f : Nat) (z : List Bool) (L R : List Cell) :
    let a := blank (width f z) L R
    let b := cycleTape t f z a
    b.1 = (counted t f 0 (initTape z)).1 ∧ b.2.1 = a ∧
    b.2.2 ≤ 5*z.length+8*f+4 := by
  intro a b
  obtain ⟨u,v,h⟩ := driveSpec t f 0 (frame L R (padded z f)) (f+1) L.length
    (by omega) (by simp [frame,padded,Nat.add_comm])
  rw [frameCount] at u
  rw [v] at h
  have e := congrArg Prod.fst u
  have d := congrArg Prod.snd u
  simp only at e d
  obtain ⟨cost,resetEq⟩ := resetCostSpec t f z L R
  have c := (countedSpec t f 0 (initTape z)).2
  unfold b cycleTape a
  rw [stageSpec]
  simp only [e,d,h,v,width,blank]
  refine ⟨True.intro,resetEq,?_⟩
  dsimp [resetCost] at cost
  omega

theorem cycleSpec (t : Table q) (f : Nat) (z : List Bool) (L R : List Cell)
    (N : Nat) (room : width f z ≤ N) :
    let a := blank N L R
    let b := cycleTape t f z a
    b.1 = (counted t f 0 (initTape z)).1 ∧ b.2.1 = a ∧
    b.2.2 ≤ 5*z.length+8*f+4 := by
  have eq : blank N L R = blank (width f z) L (List.replicate (N-width f z) none ++ R) := by
    unfold blank frame
    rw [← List.append_assoc,← copies,Nat.add_sub_of_le room]
  rw [eq]
  exact cycleExact _ _ _ _ _

def serial (t : Table q) (c k : Nat) : List (List Bool) → Tape → List Bool × Tape × Nat
  | [],a => ([],a,0)
  | z::zs,a =>
    let b := cycleTape t (polyBound c k z.length) z a
    let r := serial t c k zs b.2.1
    (b.1::r.1,r.2.1,b.2.2+r.2.2)

theorem serialSpec (t : Table q) (c k N : Nat) (zs : List (List Bool))
    (h : ∀ z ∈ zs, z.length ≤ 3*N) (L R : List Cell) :
    let a := blank (3*N+2*polyBound c k (3*N)+2) L R
    let b := serial t c k zs a
    b.1 = (execute t c k zs).1 ∧ b.2.1 = a ∧
    b.2.2 ≤ (15*N+4)*zs.length+8*batchFuel zs c k := by
  induction zs with
  | nil => simp [serial,execute,batchFuel]
  | cons z zs ih =>
    have len := h z (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    have cap : polyBound c k z.length ≤ polyBound c k (3*N) :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨e,r,b⟩ := cycleSpec t (polyBound c k z.length) z L R
      (3*N+2*polyBound c k (3*N)+2) (by unfold width; omega)
    obtain ⟨u,v,d⟩ := ih
    simp only [serial,execute,e,r,u,v,batchFuel,List.map_cons,List.sum_cons,
      List.length_cons,Nat.mul_succ] at d ⊢
    exact ⟨True.intro,True.intro,by omega⟩

theorem sharedBatch (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let a := blank (3*N+2*polyBound c k (3*N)+2) L R
    let b := serial t c k (queries x (3*n)) a
    Wire.checkOutput n rs b.1 = batchTest t c k n rs ∧ b.2.1 = a ∧
    b.2.2 ≤ (15*N+4)*N+8*polyBound (c*3^k) (k+1) N := by
  intro x N a b
  let zs := queries x (3*n)
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have num : zs.length ≤ N := by
    unfold zs queries
    rw [List.length_map,List.length_range]
    exact count
  have h : ∀ z ∈ zs, z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have s := size i (List.mem_range.mp hi)
    rw [encEq] at s
    exact s
  obtain ⟨u,v,d⟩ := serialSpec t c k N zs h L R
  exact ⟨(congrArg (Wire.checkOutput n rs) u).trans (steps t c k n rs len).1,v,
    Nat.le_trans d (Nat.add_le_add (Nat.mul_le_mul_left _ num)
      (Nat.mul_le_mul_left _ (polynomial n rs len c k)))⟩
#print axioms cycleSpec
#print axioms sharedBatch
end Slots.Graph.Machine

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

-- The first tape carries the query. Four auxiliary heads read the time limit,
-- the distance to the origin and the two sweep lengths.
inductive Mode (q : Nat) where
  | sim (s : Fin (q+1))
  | home (b : Bool)
  | east (b : Bool)
  | west (b : Bool)
  | done (b : Bool)

structure Config (q : Nat) where
  mode : Mode q
  data : Tape
  timer : Tape
  origin : Tape
  forward : Tape
  backward : Tape

def mark (i j : Nat) : Tape :=
  ⟨List.replicate j none,List.replicate i none ++ [some true]⟩

def tick (t : Table q) (a : Config q) : Config q :=
  match a.mode with
  | .sim s =>
    if a.timer.right.head?.join = some true then {a with mode := .home false}
    else match t s a.data.right.head?.join false with
    | .accept => {a with mode := .home true}
    | .reject => {a with mode := .home false}
    | .step next w dir =>
      {a with mode := .sim next, data := move a.data w dir,
              timer := move a.timer none true, origin := move a.origin none (!dir)}
  | .home b =>
    if a.origin.right.head?.join = some true then {a with mode := .east b}
    else {a with data := move a.data none false, origin := move a.origin none true}
  | .east b =>
    if a.forward.right.head?.join = some true then {a with mode := .west b}
    else {a with data := move a.data none true, forward := move a.forward none true}
  | .west b =>
    if a.backward.right.head?.join = some true then {a with mode := .done b}
    else {a with data := move a.data none false, backward := move a.backward none true}
  | .done _ => a

def clocked (t : Table q) : Nat → Config q → Config q
  | 0,a => a
  | n+1,a => clocked t n (tick t a)

theorem tickAdd (t : Table q) (i j : Nat) (a : Config q) :
    clocked t (i+j) a = clocked t j (clocked t i a) := by
  induction i generalizing a with
  | zero => simp [clocked]
  | succ i ih => rw [Nat.succ_add,clocked]; exact ih _

theorem toward (i j : Nat) : move (mark (i+1) j) none true = mark i (j+1) := by
  simp [mark,move,List.replicate_succ]

theorem away (i j : Nat) : move (mark (i+1) j) none false = mark (i+2) (j-1) := by
  cases j <;> simp [mark,move,List.replicate_succ]

theorem notYet (i j : Nat) : (mark (i+1) j).right.head?.join ≠ some true := by
  simp [mark,List.replicate_succ]

theorem simulate (t : Table q) (f : Nat) (s : Fin (q+1)) (a : Tape)
    (i j k : Nat) (pos : f < i) (u v : Tape) :
    let b := drive t f s a i
    ∃ n ≤ f+1, ∃ timer r, clocked t n ⟨.sim s,a,mark f j,mark i k,u,v⟩ =
      ⟨.home b.1,b.2.1,timer,mark b.2.2.1 r,u,v⟩ := by
  induction f generalizing a s i j k with
  | zero => exact ⟨1,by omega,_,k,rfl⟩
  | succ f ih =>
    cases i with
    | zero => omega
    | succ i =>
      intro b
      cases e : t s a.right.head?.join false with
      | accept | reject =>
        refine ⟨1,by omega,mark (f+1) j,k,?_⟩
        simp [clocked,tick,notYet,e,b,drive]
      | step next w dir =>
        cases dir
        · obtain ⟨n,h,y,r,g⟩ := ih next (move a w false) i (j+1) (k+1) (by omega)
          refine ⟨n+1,by omega,y,r,?_⟩
          simpa [clocked,tick,notYet,e,toward,b,drive] using g
        obtain ⟨n,h,y,r,g⟩ := ih next (move a w true) (i+2) (j+1) (k-1) (by omega)
        refine ⟨n+1,by omega,y,r,?_⟩
        simpa [clocked,tick,notYet,e,toward,away,b,drive] using g

theorem homeSweep (t : Table q) (i j : Nat) (b : Bool) (a timer y z : Tape) :
    clocked t (i+1) ⟨.home b,a,timer,mark i j,y,z⟩ =
      ⟨.east b,wipe false i a,timer,mark 0 (j+i),y,z⟩ := by
  induction i generalizing a j with
  | zero => rfl
  | succ i ih =>
    rw [clocked]
    simp only [tick,notYet,ite_false,toward,wipe]
    rw [ih]
    rw [show j+1+i = j+(i+1) by omega]

theorem eastSweep (t : Table q) (i j : Nat) (b : Bool) (a timer x z : Tape) :
    clocked t (i+1) ⟨.east b,a,timer,x,mark i j,z⟩ =
      ⟨.west b,wipe true i a,timer,x,mark 0 (j+i),z⟩ := by
  induction i generalizing a j with
  | zero => rfl
  | succ i ih =>
    rw [clocked]
    simp only [tick,notYet,ite_false,toward,wipe]
    rw [ih]
    rw [show j+1+i = j+(i+1) by omega]

theorem westSweep (t : Table q) (i j : Nat) (b : Bool) (a timer x y : Tape) :
    clocked t (i+1) ⟨.west b,a,timer,x,y,mark i j⟩ =
      ⟨.done b,wipe false i a,timer,x,y,mark 0 (j+i)⟩ := by
  induction i generalizing a j with
  | zero => rfl
  | succ i ih =>
    rw [clocked]
    simp only [tick,notYet,ite_false,toward,wipe]
    rw [ih]
    rw [show j+1+i = j+(i+1) by omega]

def startControl (q f : Nat) (z : List Bool) (a : Tape) : Config q :=
  ⟨.sim 0,stage f z a,mark f 0,mark (f+1) 0,mark (width f z-1) 0,mark (width f z-1) 0⟩

theorem controller (t : Table q) (f : Nat) (z : List Bool) (L R : List Cell)
    (N : Nat) (room : width f z ≤ N) :
    let a := blank N L R
    let initial := startControl q f z a
    ∃ n ≤ 5*z.length+9*f+8,
      (clocked t n initial).data = a ∧
      (clocked t n initial).mode = .done (counted t f 0 (initTape z)).1 := by
  intro a initial
  let b := drive t f 0 (stage f z a) (f+1)
  let d := width f z-1
  obtain ⟨n,h,timer,r,e⟩ := simulate t f 0 (stage f z a) (f+1) 0 0 (by omega) (mark d 0) (mark d 0)
  obtain ⟨u,v,c⟩ := cycleSpec t f z L R N room
  change b.1 = _ at u
  change clean b.2.2.1 (width f z) b.2.1 = a at v
  change f+1+2*z.length+b.2.2.2+b.2.2.1+2*d ≤ _ at c
  refine ⟨n+(b.2.2.1+1)+(d+1)+(d+1),by omega,?_⟩
  unfold initial startControl
  rw [tickAdd t _ (d+1),tickAdd t (n+(b.2.2.1+1)) (d+1),tickAdd t n (b.2.2.1+1),e,homeSweep,eastSweep,westSweep]
  exact ⟨v,congrArg Mode.done u⟩

theorem idle (t : Table q) (n : Nat) (a : Config q) (b : Bool) (h : a.mode = .done b) :
    clocked t n a = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : tick t a = a := by simp [tick,h]
    rw [clocked,e,ih]

def limit (f : Nat) (z : List Bool) := 5*z.length+9*f+8

def controlled (t : Table q) (f : Nat) (z : List Bool) (a : Tape) :=
  clocked t (limit f z) (startControl q f z a)

theorem fixedRun (t : Table q) (f : Nat) (z : List Bool) (L R : List Cell)
    (N : Nat) (room : width f z ≤ N) :
    let a := blank N L R
    let b := controlled t f z a
    b.data = a ∧ b.mode = .done (counted t f 0 (initTape z)).1 := by
  obtain ⟨n,h,u,v⟩ := controller t f z L R N room
  have e : limit f z = n+(limit f z-n) := by unfold limit; omega
  dsimp only [controlled]
  rw [e,tickAdd t n,idle t _ _ _ v]
  exact ⟨u,v⟩

def collectBits (t : Table q) (c k : Nat) : List (List Bool) → Tape → List Bool × Tape × Nat
  | [],a => ([],a,0)
  | z::zs,a =>
    let f := polyBound c k z.length
    let b := controlled t f z a
    let out := match b.mode with | .done x => x | _ => false
    let r := collectBits t c k zs b.data
    (out::r.1,r.2.1,limit f z + r.2.2)
theorem collectSpec (t : Table q) (c k N : Nat) (zs : List (List Bool))
    (h : ∀ z ∈ zs, z.length ≤ 3*N) (L R : List Cell) :
    let a := blank (3*N+2*polyBound c k (3*N)+2) L R
    let b := collectBits t c k zs a
    b.1 = (execute t c k zs).1 ∧ b.2.1 = a ∧
    b.2.2 ≤ (15*N+8)*zs.length+9*batchFuel zs c k := by
  induction zs with
  | nil => simp [collectBits,execute,batchFuel]
  | cons z zs ih =>
    have len := h z (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    have cap : polyBound c k z.length ≤ polyBound c k (3*N) :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨r,e⟩ := fixedRun t (polyBound c k z.length) z L R
      (3*N+2*polyBound c k (3*N)+2) (by unfold width; omega)
    obtain ⟨u,v,d⟩ := ih
    simp only [collectBits,execute,e,r,u,v,limit,batchFuel,List.map_cons,List.sum_cons,
      List.length_cons,Nat.mul_succ] at d ⊢
    exact ⟨True.intro,True.intro,by omega⟩

theorem controlledBatch (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let a := blank (3*N+2*polyBound c k (3*N)+2) L R
    let b := collectBits t c k (queries x (3*n)) a
    Wire.checkOutput n rs b.1 = batchTest t c k n rs ∧ b.2.1 = a ∧
    b.2.2 ≤ (15*N+8)*N+9*polyBound (c*3^k) (k+1) N := by
  intro x N a b
  let zs := queries x (3*n)
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have num : zs.length ≤ N := by
    unfold zs queries
    rw [List.length_map,List.length_range]
    exact count
  have h : ∀ z ∈ zs, z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have s := size i (List.mem_range.mp hi)
    rw [encEq] at s
    exact s
  obtain ⟨u,v,d⟩ := collectSpec t c k N zs h L R
  exact ⟨(congrArg (Wire.checkOutput n rs) u).trans (steps t c k n rs len).1,v,
    Nat.le_trans d (Nat.add_le_add (Nat.mul_le_mul_left _ num)
      (Nat.mul_le_mul_left _ (polynomial n rs len c k)))⟩

#print axioms fixedRun
#print axioms controlledBatch
end Slots.Graph.Machine

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

-- Stationary write in the multitape model, followed by left moves.
def plant (a : Tape) : Tape := ⟨a.left,some true :: a.right.tail⟩
def extendMark (a : Tape) := move a a.right.head?.join false
def emptyAux : Tape := ⟨[],[]⟩
theorem extendSpec (i : Nat) : extendMark (mark i 0) = mark (i+1) 0 := by
  cases i <;> simp [extendMark,move,mark,List.replicate_succ]

inductive Setup where
  | seed | first | fuel | extra | put (b : Bool) | rewind

def setupStep (op : Setup) (a : Config q) : Config q :=
  match op with
  | .seed => {a with timer := plant a.timer, origin := plant a.origin,
                     forward := plant a.forward, backward := plant a.backward}
  | .first => {a with data := move a.data none true, origin := extendMark a.origin,
                      forward := extendMark a.forward, backward := extendMark a.backward}
  | .fuel => {a with data := move a.data none true, timer := extendMark a.timer,
                     origin := extendMark a.origin, forward := extendMark a.forward,
                     backward := extendMark a.backward}
  | .extra => {a with forward := extendMark a.forward, backward := extendMark a.backward}
  | .put b => {a with data := move a.data (some b) true, forward := extendMark a.forward,
                      backward := extendMark a.backward}
  | .rewind => {a with data := move a.data a.data.right.head?.join false}

def setupRun : List Setup → Config q → Config q
  | [],a => a
  | op::ops,a => setupRun ops (setupStep op a)

theorem setupAppend (xs ys : List Setup) (a : Config q) :
    setupRun (xs++ys) a = setupRun ys (setupRun xs a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons op xs ih => exact ih _

def seeded (q : Nat) (a : Tape) (i j d : Nat) : Config q :=
  ⟨.sim 0,a,mark i 0,mark j 0,mark d 0,mark d 0⟩
def initialBlank (q : Nat) (a : Tape) : Config q :=
  ⟨.sim 0,a,emptyAux,emptyAux,emptyAux,emptyAux⟩

def fuelOps (f : Nat) := (List.replicate f [Setup.fuel,Setup.extra]).flatten
def writeOps (z : List Bool) := z.map Setup.put ++ List.replicate z.length Setup.rewind
def program (f : Nat) (z : List Bool) := Setup.seed :: Setup.first :: (fuelOps f ++ writeOps z)

theorem fuelSetup (f i j d : Nat) (a : Tape) :
    setupRun (fuelOps f) (seeded q a i j d) =
    seeded q (wipe true f a) (i+f) (j+f) (d+2*f) := by
  induction f generalizing a i j d with
  | zero => rfl
  | succ f ih =>
    simp only [fuelOps,List.replicate_succ,List.flatten_cons,List.cons_append,List.nil_append,
      setupRun,seeded,setupStep,extendSpec,wipe]
    unfold fuelOps seeded at ih
    rw [ih]
    congr 2 <;> omega

theorem writeSetup (z : List Bool) (i j d : Nat) (a : Tape) :
    setupRun (writeOps z) (seeded q a i j d) =
    seeded q (loadBits z a) i j (d+z.length) := by
  induction z generalizing a d with
  | nil => rfl
  | cons x xs ih =>
    have eq : writeOps (x::xs) = Setup.put x :: (writeOps xs ++ [.rewind]) := by
      simp [writeOps,List.replicate_succ',List.append_assoc]
    rw [eq,setupRun,setupAppend]
    have h : setupStep (.put x) (seeded q a i j d) =
        seeded q (move a (some x) true) i j (d+1) := by simp [setupStep,seeded,extendSpec]
    rw [h,ih,List.length_cons,show d+1+xs.length = d+(xs.length+1) by omega]
    rfl

theorem setupSpec (f : Nat) (z : List Bool) (a : Tape) :
    setupRun (program f z) (initialBlank q a) = startControl q f z a := by
  have h : setupStep .first (setupStep .seed (initialBlank q a)) =
      seeded q (move a none true) 0 1 1 := rfl
  rw [program,setupRun,setupRun,h,setupAppend,fuelSetup,writeSetup]
  rw [show 1+2*f+z.length = width f z-1 by unfold width; omega,
    Nat.zero_add,Nat.add_comm 1 f]
  rfl

theorem setupLength (f : Nat) (z : List Bool) :
    (program f z).length = 2+2*f+2*z.length := by
  have h : (fuelOps f).length = 2*f := by
    induction f with
    | zero => rfl
    | succ f ih =>
      unfold fuelOps at *
      rw [List.replicate_succ,List.flatten_cons,List.length_append,ih]
      simp; omega
  simp [program,writeOps,h]; omega

inductive Phase where
  | seed | first | budget | extra | copy | back | ready
structure Loader (q : Nat) where
  phase : Phase
  source : Tape
  work : Config q

def pulse (a : Loader q) : Loader q :=
  let x := a.source.right.head?.join
  match a.phase with
  | .seed => ⟨.first,a.source,setupStep .seed a.work⟩
  | .first => ⟨.budget,a.source,setupStep .first a.work⟩
  | .budget =>
    if x = some true then ⟨.extra,move a.source none true,setupStep .fuel a.work⟩
    else ⟨.copy,move a.source none true,a.work⟩
  | .extra => ⟨.budget,a.source,setupStep .extra a.work⟩
  | .copy =>
    match x with
    | some b => ⟨.copy,move a.source x true,setupStep (.put b) a.work⟩
    | none => ⟨.back,move a.source none false,a.work⟩
  | .back =>
    if x = none then ⟨.ready,a.source,a.work⟩
    else ⟨.back,move a.source none false,setupStep .rewind a.work⟩
  | .ready => a

def boot : Nat → Loader q → Loader q
  | 0,a => a
  | n+1,a => boot n (pulse a)

theorem bootAdd (i j : Nat) (a : Loader q) :
    boot (i+j) a = boot j (boot i a) := by
  induction i generalizing a with
  | zero => simp [boot]
  | succ i ih => rw [Nat.succ_add,boot]; exact ih _

theorem copyPhase (z : List Bool) (x : Cell) (xs : List Cell) (a : Config q) :
    boot (2*z.length+1) ⟨.copy,⟨x::xs,z.map some⟩,a⟩ =
      ⟨.back,⟨xs,x::List.replicate (z.length+1) none⟩,setupRun (writeOps z) a⟩ := by
  induction z generalizing x xs a with
  | nil => rfl
  | cons y ys ih =>
    have e : writeOps (y::ys) = Setup.put y :: (writeOps ys ++ [.rewind]) := by
      simp [writeOps,List.replicate_succ',List.append_assoc]
    rw [e,setupRun,setupAppend,List.length_cons,
        show 2*(ys.length+1)+1 = (2*ys.length+1+1)+1 by omega,boot,
        bootAdd (2*ys.length+1) 1]
    change boot 1 (boot (2*ys.length+1)
      ⟨.copy,⟨some y::x::xs,ys.map some⟩,setupStep (.put y) a⟩) = _
    rw [ih,List.replicate_succ (n:=ys.length+1)]
    rfl

theorem budgetPhase (f : Nat) (z : List Bool) (xs : List Cell) (a : Config q) :
    boot (2*f+1) ⟨.budget,⟨xs,(List.replicate f true ++ false::z).map some⟩,a⟩ =
      ⟨.copy,⟨none::(List.replicate f none ++ xs),z.map some⟩,setupRun (fuelOps f) a⟩ := by
  induction f generalizing xs a with
  | zero => rfl
  | succ f ih =>
    rw [show 2*(f+1)+1 = 2*f+1+1+1 by omega,boot,boot]
    rw [List.replicate_succ (n:=f) (a:=true)]
    simp only [fuelOps,List.replicate_succ,List.flatten_cons,List.cons_append,
      List.nil_append,setupRun]
    have h := ih (none::xs) (setupStep .extra (setupStep .fuel a))
    rw [← List.singleton_append (x:=none) (l:=xs),← List.append_assoc,← List.replicate_succ'] at h
    exact h

def inputLoader (q f : Nat) (z : List Bool) (a : Tape) : Loader q :=
  ⟨.seed,initTape (List.replicate f true ++ false::z),initialBlank q a⟩

def bootTime (f : Nat) (z : List Bool) := 2*f+2*z.length+5

theorem bootSpec (f : Nat) (z : List Bool) (a : Tape) :
    boot (bootTime f z) (inputLoader q f z a) =
      ⟨.ready,⟨List.replicate f none, List.replicate (z.length+2) none⟩,
        startControl q f z a⟩ := by
  rw [show bootTime f z = ((2*f+1+(2*z.length+1))+1)+1+1 by unfold bootTime; omega,
    boot,boot,bootAdd (2*f+1+(2*z.length+1)) 1,bootAdd (2*f+1)]
  let c := setupStep .first (setupStep .seed (initialBlank q a))
  change boot 1 (boot (2*z.length+1) (boot (2*f+1)
    ⟨.budget,⟨[],(List.replicate f true ++ false::z).map some⟩,c⟩)) = _
  rw [budgetPhase,copyPhase,List.append_nil,← setupSpec,program,setupRun,setupRun,setupAppend]
  rw [List.replicate_succ (n:=z.length+1)]
  rfl

def loaded (t : Table q) (f : Nat) (z : List Bool) (a : Tape) :=
  clocked t (limit f z) (boot (bootTime f z) (inputLoader q f z a)).work

theorem loadedSpec (t : Table q) (f : Nat) (z : List Bool) (L R : List Cell)
    (N : Nat) (room : width f z ≤ N) :
    let a := blank N L R
    let b := loaded t f z a
    b.data = a ∧ b.mode = .done (counted t f 0 (initTape z)).1 ∧
    bootTime f z + limit f z = 7*z.length+11*f+13 := by
  intro a b
  have e : b = controlled t f z a := by unfold b loaded; rw [bootSpec]; rfl
  rw [e]
  have h := fixedRun t f z L R N room
  exact ⟨h.1,h.2,by unfold bootTime limit; omega⟩
#print axioms bootSpec
#print axioms loadedSpec
end Slots.Graph.Machine

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}
def loadedBits (t : Table q) (c k : Nat) : List (List Bool) → Tape → List Bool × Tape × Nat
  | [],a => ([],a,0)
  | z::zs,a =>
    let f := polyBound c k z.length
    let b := loaded t f z a
    let out := match b.mode with | .done x => x | _ => false
    let r := loadedBits t c k zs b.data
    (out::r.1,r.2.1,bootTime f z + limit f z + r.2.2)
theorem loadedBitsSpec (t : Table q) (c k N : Nat) (zs : List (List Bool))
    (h : ∀ z ∈ zs, z.length ≤ 3*N) (L R : List Cell) :
    let a := blank (3*N+2*polyBound c k (3*N)+2) L R
    let b := loadedBits t c k zs a
    b.1 = (execute t c k zs).1 ∧ b.2.1 = a ∧
    b.2.2 ≤ (21*N+13)*zs.length+11*batchFuel zs c k := by
  induction zs with
  | nil => simp [loadedBits,execute,batchFuel]
  | cons z zs ih =>
    have len := h z (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    have cap : polyBound c k z.length ≤ polyBound c k (3*N) :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨r,e,cost⟩ := loadedSpec t (polyBound c k z.length) z L R
      (3*N+2*polyBound c k (3*N)+2) (by unfold width; omega)
    obtain ⟨u,v,d⟩ := ih
    simp only [loadedBits,execute,e,r,u,v,cost,batchFuel,List.map_cons,List.sum_cons,
      List.length_cons,Nat.mul_succ] at d ⊢
    exact ⟨True.intro,True.intro,by omega⟩

theorem loadedBatch (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let a := blank (3*N+2*polyBound c k (3*N)+2) L R
    let b := loadedBits t c k (queries x (3*n)) a
    Wire.checkOutput n rs b.1 = batchTest t c k n rs ∧ b.2.1 = a ∧
    b.2.2 ≤ (21*N+13)*N+11*polyBound (c*3^k) (k+1) N := by
  intro x N a b
  let zs := queries x (3*n)
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have num : zs.length ≤ N := by
    unfold zs queries
    rw [List.length_map,List.length_range]
    exact count
  have h : ∀ z ∈ zs, z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have s := size i (List.mem_range.mp hi)
    rw [encEq] at s
    exact s
  obtain ⟨u,v,d⟩ := loadedBitsSpec t c k N zs h L R
  exact ⟨(congrArg (Wire.checkOutput n rs) u).trans (steps t c k n rs len).1,v,
    Nat.le_trans d (Nat.add_le_add (Nat.mul_le_mul_left _ num)
      (Nat.mul_le_mul_left _ (polynomial n rs len c k)))⟩


#print axioms loadedBatch
end Slots.Graph.Machine

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def prepared (a : Config q) (x : Tape) (i j d : Nat) : Prop :=
  ∃ l m n p, a = ⟨.sim 0,x,mark i l,mark j m,mark d n,mark d p⟩

theorem extendAny (i j : Nat) : extendMark (mark i j) = mark (i+1) (j-1) := by
  cases i <;> cases j <;> simp [extendMark,move,mark,List.replicate_succ]

theorem fuelAny (f : Nat) {i j d : Nat} {x : Tape} {a : Config q}
    (h : prepared a x i j d) :
    prepared (setupRun (fuelOps f) a) (wipe true f x) (i+f) (j+f) (d+2*f) := by
  induction f generalizing a x i j d with
  | zero => exact h
  | succ f ih =>
    have step : prepared (setupStep .extra (setupStep .fuel a)) (move x none true)
        (i+1) (j+1) (d+2) := by
      obtain ⟨l,m,n,p,rfl⟩ := h
      exact ⟨l-1,m-1,n-1-1,p-1-1,by simp [setupStep,extendAny]⟩
    have e : fuelOps (f+1) = .fuel :: .extra :: fuelOps f := by
      simp [fuelOps,List.replicate_succ]
    rw [e,setupRun,setupRun,wipe]
    rw [show i+(f+1)=i+1+f by omega,show j+(f+1)=j+1+f by omega,show d+2*(f+1)=d+2+2*f by omega]
    exact ih step

theorem writeAny (z : List Bool) {i j d : Nat} {x : Tape} {a : Config q}
    (h : prepared a x i j d) :
    prepared (setupRun (writeOps z) a) (loadBits z x) i j (d+z.length) := by
  induction z generalizing a x d with
  | nil => exact h
  | cons b bs ih =>
    have step : prepared (setupStep (.put b) a) (move x (some b) true) i j (d+1) := by
      obtain ⟨l,m,n,p,rfl⟩ := h
      exact ⟨l,m,n-1,p-1,by simp [setupStep,extendAny]⟩
    have e : writeOps (b::bs) = Setup.put b :: (writeOps bs ++ [.rewind]) := by
      simp [writeOps,List.replicate_succ',List.append_assoc]
    rw [e,setupRun,setupAppend,List.length_cons,show d+(bs.length+1)=d+1+bs.length by omega]
    obtain ⟨l,m,n,p,g⟩ := ih step
    rw [g]
    exact ⟨l,m,n,p,rfl⟩

def resume (f : Nat) (z : List Bool) (a : Config q) : Config q :=
  (boot (bootTime f z) ⟨.seed,initTape (List.replicate f true ++ false::z),a⟩).work

theorem resumeSpec (f : Nat) (z : List Bool) {a : Config q} {x : Tape}
    (h : prepared a x 0 0 0) :
    prepared (resume f z a) (stage f z x) f (f+1) (width f z-1) := by
  have first : prepared (setupStep .first (setupStep .seed a)) (move x none true) 0 1 1 := by
    obtain ⟨l,m,n,p,rfl⟩ := h
    have same (j : Nat) : plant (mark 0 j) = mark 0 j := rfl
    exact ⟨l,m-1,n-1,p-1,by simp [setupStep,same,extendAny]⟩
  unfold resume
  rw [show bootTime f z = ((2*f+1+(2*z.length+1))+1)+1+1 by unfold bootTime; omega,
    boot,boot,bootAdd (2*f+1+(2*z.length+1)) 1,bootAdd (2*f+1)]
  let c := setupStep .first (setupStep .seed a)
  change prepared (boot 1 (boot (2*z.length+1) (boot (2*f+1)
    ⟨.budget,⟨[],(List.replicate f true ++ false::z).map some⟩,c⟩))).work _ _ _ _
  rw [budgetPhase,copyPhase]
  have u := writeAny z (fuelAny f first)
  rw [show 1+2*f+z.length = width f z-1 by unfold width; omega,
    Nat.zero_add,Nat.add_comm 1 f] at u
  exact u

theorem simulateTimer (t : Table q) (f : Nat) (s : Fin (q+1)) (a : Tape)
    (i j k : Nat) (pos : f < i) (u v : Tape) :
    let b := drive t f s a i
    ∃ n ≤ f+1, ∃ left ≤ f, ∃ used r, clocked t n ⟨.sim s,a,mark f j,mark i k,u,v⟩ =
      ⟨.home b.1,b.2.1,mark left used,mark b.2.2.1 r,u,v⟩ := by
  induction f generalizing a s i j k with
  | zero => exact ⟨1,by omega,0,by omega,j,k,rfl⟩
  | succ f ih =>
    cases i with
    | zero => omega
    | succ i =>
      intro b
      cases e : t s a.right.head?.join false with
      | accept | reject =>
        refine ⟨1,by omega,f+1,by omega,j,k,?_⟩
        simp [clocked,tick,notYet,e,b,drive]
      | step next w dir =>
        cases dir
        · obtain ⟨n,h,y,hy,w0,r,g⟩ := ih next (move a w false) i (j+1) (k+1) (by omega)
          refine ⟨n+1,by omega,y,by omega,w0,r,?_⟩
          simpa [clocked,tick,notYet,e,toward,b,drive] using g
        obtain ⟨n,h,y,hy,w0,r,g⟩ := ih next (move a w true) (i+2) (j+1) (k-1) (by omega)
        refine ⟨n+1,by omega,y,by omega,w0,r,?_⟩
        simpa [clocked,tick,notYet,e,toward,away,b,drive] using g

def seekMark : Nat → Tape → Tape
  | 0,a => a
  | f+1,a => if a.right.head?.join = some true then a else seekMark f (move a none true)

theorem seekCorrect (f i j : Nat) (le : i ≤ f) :
    seekMark f (mark i j) = mark 0 (j+i) := by
  induction f generalizing i j with
  | zero => have : i = 0 := by omega
            subst i; rfl
  | succ f ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [seekMark,ite_eq_right (notYet _ _),toward,ih _ _ (by omega)]
      rw [show j+1+i=j+(i+1) by omega]

def reuseQuery (t : Table q) (f : Nat) (z : List Bool) (a : Config q) : Bool × Config q :=
  let b := clocked t (limit f z) (resume f z a)
  let ans := match b.mode with | .done bit => bit | _ => false
  (ans,{b with mode := .sim 0, timer := seekMark f b.timer})

theorem reuseSpec (t : Table q) (f : Nat) (z : List Bool) (L R : List Cell)
    (N : Nat) (room : width f z ≤ N) (a : Config q) (init : prepared a (blank N L R) 0 0 0) :
    let out := reuseQuery t f z a
    out.1 = (counted t f 0 (initTape z)).1 ∧ prepared out.2 (blank N L R) 0 0 0 := by
  let x := blank N L R
  let b := drive t f 0 (stage f z x) (f+1)
  let d := width f z-1
  obtain ⟨l,m,o,p,start⟩ := resumeSpec f z init
  obtain ⟨n,h,i,hi,j,r,e⟩ := simulateTimer t f 0 (stage f z x) (f+1) l m (by omega)
    (mark d o) (mark d p)
  obtain ⟨u,v,c⟩ := cycleSpec t f z L R N room
  change b.1 = _ at u
  change clean b.2.2.1 (width f z) b.2.1 = x at v
  change f+1+2*z.length+b.2.2.2+b.2.2.1+2*d ≤ _ at c
  let steps := n+(b.2.2.1+1)+(d+1)+(d+1)
  have le : steps ≤ limit f z := by unfold steps limit; omega
  have done : clocked t steps (resume f z a) =
      ⟨.done b.1,x,mark i j,mark 0 (r+b.2.2.1),mark 0 (o+d),mark 0 (p+d)⟩ := by
    unfold steps
    rw [start,tickAdd t _ (d+1),tickAdd t (n+(b.2.2.1+1)) (d+1),tickAdd t n (b.2.2.1+1),
      e,homeSweep,eastSweep,westSweep]
    exact congrArg (fun y => Config.mk (.done b.1) y (mark i j) (mark 0 (r+b.2.2.1))
      (mark 0 (o+d)) (mark 0 (p+d))) v
  unfold reuseQuery
  rw [← Nat.add_sub_of_le le,tickAdd t steps,done,idle t _ _ b.1 rfl]
  exact ⟨u,j+i,r+b.2.2.1,o+d,p+d,by simp only [seekCorrect f i j hi]; rfl⟩

def recycle (t : Table q) (c k : Nat) : List (List Bool) → Config q → List Bool × Config q × Nat
  | [],a => ([],a,0)
  | z::zs,a =>
    let f := polyBound c k z.length
    let b := reuseQuery t f z a
    let r := recycle t c k zs b.2
    (b.1::r.1,r.2.1,bootTime f z + limit f z + f + 1 + r.2.2)

theorem recycleSpec (t : Table q) (c k N : Nat) (zs : List (List Bool))
    (h : ∀ z ∈ zs, z.length ≤ 3*N) (L R : List Cell) (s : Config q)
    (ready : prepared s (blank (3*N+2*polyBound c k (3*N)+2) L R) 0 0 0) :
    let a := blank (3*N+2*polyBound c k (3*N)+2) L R
    let b := recycle t c k zs s
    b.1 = (execute t c k zs).1 ∧ prepared b.2.1 a 0 0 0 ∧
    b.2.2 ≤ (21*N+14)*zs.length+12*batchFuel zs c k := by
  induction zs generalizing s with
  | nil => exact ⟨rfl,ready,Nat.zero_le _⟩
  | cons z zs ih =>
    have len := h z (by simp)
    have cap : polyBound c k z.length ≤ polyBound c k (3*N) :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨e,r⟩ := reuseSpec t (polyBound c k z.length) z L R
      (3*N+2*polyBound c k (3*N)+2) (by unfold width; omega) s ready
    obtain ⟨u,v,d⟩ := ih (fun x hx => h x (by simp [hx])) _ r
    simp only [recycle,execute,e,u,bootTime,limit,batchFuel,List.map_cons,List.sum_cons,
      List.length_cons,Nat.mul_succ] at d ⊢
    exact ⟨True.intro,v,by omega⟩

def prime (q : Nat) (x : Tape) := setupStep .seed (initialBlank q x)
theorem recycledBatch (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let a := blank (3*N+2*polyBound c k (3*N)+2) L R
    let b := recycle t c k (queries x (3*n)) (prime q a)
    Wire.checkOutput n rs b.1 = batchTest t c k n rs ∧ prepared b.2.1 a 0 0 0 ∧
    b.2.2 ≤ (21*N+14)*N+12*polyBound (c*3^k) (k+1) N := by
  intro x N a b
  let zs := queries x (3*n)
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have num : zs.length ≤ N := by
    unfold zs queries
    rw [List.length_map,List.length_range]
    exact count
  have h : ∀ z ∈ zs, z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have s := size i (List.mem_range.mp hi)
    rw [encEq] at s
    exact s
  obtain ⟨u,v,d⟩ := recycleSpec t c k N zs h L R (prime q a) ⟨0,0,0,0,rfl⟩
  exact ⟨(congrArg (Wire.checkOutput n rs) u).trans (steps t c k n rs len).1,v,
    Nat.le_trans d (Nat.add_le_add (Nat.mul_le_mul_left _ num)
      (Nat.mul_le_mul_left _ (polynomial n rs len c k)))⟩



#print axioms reuseSpec
#print axioms recycledBatch
end Slots.Graph.Machine

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

-- Emit each bit before asking the next query. Rewind one position on return.
def spool (t : Table q) (c k : Nat) : List (List Bool) → Config q → Tape → Tape × Config q × Nat
  | [],s,a => (a,s,0)
  | z::zs,s,a =>
    let f := polyBound c k z.length
    let b := reuseQuery t f z s
    let r := spool t c k zs b.2 (move a (some b.1) true)
    (move r.1 r.1.right.head?.join false,r.2.1,bootTime f z + limit f z + f + 3 + r.2.2)

theorem spoolSpec (t : Table q) (c k : Nat) (zs : List (List Bool)) (s : Config q)
    (L : List Cell) :
    let b := recycle t c k zs s
    spool t c k zs s ⟨L,List.replicate (zs.length+1) none⟩ =
      (⟨L,b.1.map some ++ [none]⟩,b.2.1,b.2.2 + 2*zs.length) := by
  induction zs generalizing s L with
  | nil => rfl
  | cons z zs ih =>
    let f := polyBound c k z.length
    let b := reuseQuery t f z s
    let r := recycle t c k zs b.2
    have a : move ⟨L,List.replicate ((z::zs).length+1) none⟩ (some b.1) true =
        ⟨some b.1::L,List.replicate (zs.length+1) none⟩ := by
      simp [move,List.replicate_succ]
    have back (xs : List Bool) : move ⟨some b.1::L,xs.map some ++ [none]⟩
        (xs.map some ++ [none]).head?.join false = ⟨L,some b.1::(xs.map some ++ [none])⟩ := by
      cases xs <;> rfl
    simp only [spool,recycle]
    rw [a,ih]
    simp only [List.map_cons,List.cons_append,List.length_cons]
    rw [back]
    congr 2 <;> omega

def lookupTape (e : Nat) : Nat → Tape → Nat → Nat × Tape × Nat
  | 0,a,_ => (0,a,0)
  | f+1,a,k =>
    match a.right.head?.join with
    | none => (0,a,0)
    | some b =>
      if !b && k == e then (0,a,1) else
      let r := lookupTape e f (move a (some b) true) (if b then k+1 else 0)
      (if b then r.1 else r.1+1, move r.2.1 r.2.1.right.head?.join false,r.2.2+2)

def stored (L : List Cell) (bs : List Bool) : Tape := ⟨L,bs.map some ++ [none]⟩

theorem lookupSpec (e f : Nat) (bs : List Bool) (k : Nat) (L : List Cell)
    (enough : bs.length ≤ f) :
    let r := lookupTape e f (stored L bs) k
    r.1 = (seek e bs k).1 ∧ r.2.1 = stored L bs ∧ r.2.2 ≤ 2*bs.length := by
  induction bs generalizing f k L with
  | nil => cases f <;> exact ⟨rfl,rfl,Nat.zero_le _⟩
  | cons b bs ih =>
    cases f with
    | zero => simp at enough
    | succ f =>
      have back : move (stored (some b::L) bs) (stored (some b::L) bs).right.head?.join false =
          stored L (b::bs) := by cases bs <;> rfl
      have step : move (stored L (b::bs)) (some b) true = stored (some b::L) bs := rfl
      have head : (stored L (b::bs)).right.head?.join = some b := rfl
      obtain ⟨u,v,d⟩ := ih f (if b then k+1 else 0) (some b::L) (by simpa using enough)
      rw [lookupTape,head]
      simp only [step,v,back,u]
      cases b <;> by_cases h : k=e <;> simp [h,seek] at * <;> omega

def tapeCheck (n f : Nat) : List Vertex → Tape → Bool × Tape × Nat
  | [],a => (true,a,0)
  | r::rs,a =>
    let x := lookupTape r.x f a 0
    let y := lookupTape r.y f x.2.1 0
    let z := lookupTape r.z f y.2.1 0
    let t := tapeCheck n f rs z.2.1
    (([paint n x.1,paint n y.1,paint n z.1].isPerm [0,1,2]) && t.1,
      t.2.1,x.2.2+y.2.2+z.2.2+t.2.2)

theorem tapeCheckSpec (n f : Nat) (rs : List Vertex) (bs : List Bool) (L : List Cell)
    (h : bs.length ≤ f) :
    let out := tapeCheck n f rs (stored L bs)
    out.1 = (scan n bs rs).1 ∧ out.2.1 = stored L bs ∧ out.2.2 ≤ 6*bs.length*rs.length := by
  induction rs with
  | nil => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | cons r rs ih =>
    obtain ⟨a,b,c⟩ := lookupSpec r.x f bs 0 L h
    obtain ⟨d,e,g⟩ := lookupSpec r.y f bs 0 L h
    obtain ⟨i,j,k⟩ := lookupSpec r.z f bs 0 L h
    obtain ⟨u,v,w⟩ := ih
    simp only [tapeCheck,scan,b,e,j,a,d,i,u,v,List.length_cons,Nat.mul_succ]
    exact ⟨True.intro,True.intro,by omega⟩

theorem recycleLength (t : Table q) (c k : Nat) (zs : List (List Bool)) (s : Config q) :
    (recycle t c k zs s).1.length = zs.length := by
  induction zs generalizing s with
  | nil => rfl
  | cons z zs ih => simp [recycle,ih]

def tapeDecision (t : Table q) (c k n : Nat) (rs : List Vertex) (L R : List Cell) :=
  let x := Wire.input (3*n) rs
  let N := x.length
  let a := blank (3*N+2*polyBound c k (3*N)+2) L R
  let zs := queries x (3*n)
  let b := spool t c k zs (prime q a) ⟨[],List.replicate (zs.length+1) none⟩
  let result := tapeCheck n N rs b.1
  (result.1,result.2.1,b.2.2+result.2.2)

theorem answerBound (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let b := tapeDecision t c k n rs L R
    b.1 = batchTest t c k n rs ∧
    b.2.1 = stored [] (execute t c k (queries x (3*n))).1 ∧
    b.2.2 ≤ (27*N+16)*N+12*polyBound (c*3^k) (k+1) N := by
  intro x N b
  let zs := queries x (3*n)
  let a := blank (3*N+2*polyBound c k (3*N)+2) L R
  let s := prime q a
  let bs := (recycle t c k zs s).1
  have num : zs.length ≤ N := by
    unfold zs queries
    rw [List.length_map,List.length_range]
    exact (Wire.queryBounds n rs len).1
  have enough : bs.length ≤ N := by unfold bs; rw [recycleLength]; exact num
  have rows : rs.length ≤ N := by unfold N x; rw [Wire.inSize]; omega
  have sub : ∀ z ∈ zs, z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have h := (Wire.queryBounds n rs len).2 i (List.mem_range.mp hi)
    rw [encEq] at h
    exact h
  have same : bs = (execute t c k zs).1 :=
    (recycleSpec t c k N zs sub L R s ⟨0,0,0,0,rfl⟩).1
  obtain ⟨ok,_,cost⟩ := recycledBatch t c k n rs len L R
  obtain ⟨u,v,d⟩ := tapeCheckSpec n N rs bs [] enough
  have e : b = ((tapeCheck n N rs (stored [] bs)).1,(tapeCheck n N rs (stored [] bs)).2.1,
      (recycle t c k zs s).2.2 + 2*zs.length + (tapeCheck n N rs (stored [] bs)).2.2) := by
    dsimp only [b,tapeDecision]
    rw [spoolSpec]
    rfl
  rw [e]
  refine ⟨u.trans ((scanSpec n bs rs).1.trans ok),v.trans (congrArg (stored []) same),?_⟩
  have m := Nat.mul_le_mul (Nat.mul_le_mul_left 6 enough) rows
  change (recycle t c k zs s).2.2 ≤ (21*N+14)*N+12*polyBound (c*3^k) (k+1) N at cost
  simp only
  have eq : (27*N+16)*N = (21*N+14)*N+2*N+6*N*N := by grind
  rw [eq]
  omega
#print axioms answerBound
end Slots.Graph.Machine

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel

def bump : List Bool → List Bool
  | [] => [true]
  | false::bs => true::bs
  | true::bs => false::bump bs

theorem bumpBinary (i : Nat) : bump (binary i) = binary (i+1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simp [binary,bump]
    | succ n =>
      conv => lhs; arg 1; rw [binary]
      conv => rhs; rw [binary]
      by_cases e : (n+1)%2 = 1
      · rw [e,show (n+2)%2 = 0 by omega,show (n+2)/2 = (n+1)/2+1 by omega]
        change false :: bump (binary ((n+1)/2)) = false :: binary ((n+1)/2+1)
        rw [ih _ (by omega)]
      rw [show (n+1)%2 = 0 by omega,show (n+2)%2 = 1 by omega,show (n+2)/2 = (n+1)/2 by omega]
      rfl

def skip : List Bool → List Bool
  | [] => []
  | false::bs => bs
  | true::bs => skip bs

theorem skipPrefix (n : Nat) (bs : List Bool) :
    skip (List.replicate n true ++ false::bs) = bs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,skip,ih]

def tokens : List Bool → List Unit
  | [] | false::_ => []
  | true::bs => ()::tokens bs

theorem tokenLength (m : Nat) (bs : List Bool) :
    (tokens (List.replicate m true ++ false::bs)).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.cons_append,tokens,List.length_cons,ih]

def docs (x : List Bool) := tokens (skip (skip x))

theorem parseDocs (m : Nat) (rs : List Vertex) : (docs (Wire.input m rs)).length = m := by
  simp only [docs,Wire.input,Wire.pair,Wire.encodeNat,List.append_assoc,
    List.cons_append,List.nil_append,skipPrefix,tokenLength]

def triangle : List Unit → List Unit
  | [] => []
  | x::xs => (x::xs) ++ triangle xs

theorem triangleLength (l : List Unit) : (triangle l).length = l.length*(l.length+1)/2 := by
  have h : 2*(triangle l).length = l.length*(l.length+1) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [triangle,List.length_append,List.length_cons]
      grind
  omega

def makeQueries (x : List Bool) : List Unit → List Bool → List (List Bool)
  | [],_ => []
  | _::xs,bs => (x.map (fun _ => true) ++ [false] ++ x ++ bs) :: makeQueries x xs (bump bs)

theorem enumerateFrom (x : List Bool) (l : List Unit) (i : Nat) :
    makeQueries x l (binary i) =
      (List.range l.length).map (fun j => pair x (binary (i+j))) := by
  induction l generalizing i with
  | nil => rfl
  | cons u l ih =>
    have consts : x.map (fun _ => true) = List.replicate x.length true := by
      clear ih
      induction x with
      | nil => rfl
      | cons b xs hi => simp [List.replicate_succ,hi]
    rw [makeQueries,bumpBinary,ih,List.length_cons,List.range_succ_eq_map,
      List.map_cons,List.map_map,consts]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [show i+1+j=i+(j+1) by omega]

def generate (x : List Bool) := makeQueries x (triangle (docs x)) []

theorem generateSpec (m : Nat) (rs : List Vertex) :
    generate (Wire.input m rs) = queries (Wire.input m rs) m := by
  unfold generate
  rw [show ([] : List Bool) = binary 0 by rw [binary],enumerateFrom,triangleLength,parseDocs]
  simp [queries]

def touches : List Bool → Nat
  | [] | false::_ => 1
  | true::xs => touches xs + 1

def ones (bs : List Bool) := (bs.filter id).length

theorem carry (bs : List Bool) : touches bs + ones (bump bs) = ones bs + 2 := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [ones,bump,touches] at ih ⊢ <;> omega

def ripple : List Unit → List Bool → Nat
  | [],_ => 0
  | _::xs,b => touches b + ripple xs (bump b)

theorem rippleBound (xs : List Unit) (bs : List Bool) :
    ripple xs bs ≤ 2*xs.length + ones bs := by
  induction xs generalizing bs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    specialize ih (bump bs)
    have := carry bs
    rw [ripple,List.length_cons]
    omega

-- Fixed exponent. Each pass copies the preceding unary word once for
-- the empty prefix and once for each bit.
def stretch (u : List Bool) : List Bool → List Bool
  | [] => u
  | _::zs => u ++ stretch u zs

def unaryFuel (c : Nat) (z : List Bool) : Nat → List Bool
  | 0 => List.replicate c true
  | k+1 => stretch (unaryFuel c z k) z

theorem stretchSpec (n : Nat) (z : List Bool) :
    stretch (List.replicate n true) z = List.replicate (n*(z.length+1)) true := by
  induction z with
  | nil => simp [stretch]
  | cons x xs ih =>
    rw [stretch,ih,List.length_cons,Nat.mul_succ n (xs.length+1),Nat.add_comm _ n]
    generalize n*(xs.length+1) = m
    clear ih
    induction n with
    | zero => simp
    | succ n h => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,List.cons_append,h]

theorem fuelWord (c : Nat) (z : List Bool) (k : Nat) :
    unaryFuel c z k = List.replicate (polyBound c k z.length) true := by
  induction k with
  | zero => simp [unaryFuel,polyBound]
  | succ k ih =>
    rw [unaryFuel,ih,stretchSpec]
    simp [polyBound,Nat.pow_succ,Nat.mul_assoc]

def sources (c k : Nat) (x : List Bool) :=
  (generate x).map fun z => unaryFuel c z k ++ false::z

theorem sourceSize (c k n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let x := Wire.input (3*n) rs
    let N := x.length
    ((sources c k x).map List.length).sum ≤
      polyBound (c*3^k) (k+1) N + (3*N+1)*N ∧
    ripple (triangle (docs x)) [] ≤ 2*N := by
  intro x N
  obtain ⟨num,size⟩ := Wire.queryBounds n rs len
  constructor
  · have aux (zs : List (List Bool)) (h : ∀ z ∈ zs, z.length ≤ 3*N) :
        ((zs.map (fun z => unaryFuel c z k ++ false::z)).map List.length).sum ≤
          batchFuel zs c k + (3*N+1)*zs.length := by
      induction zs with
      | nil => simp [batchFuel]
      | cons z zs ih =>
        specialize ih (fun y hy => h y (by simp [hy]))
        have := h z (by simp)
        simp only [List.map_cons,List.sum_cons,List.length_append,fuelWord,
          List.length_replicate,List.length_cons,batchFuel,Nat.mul_succ] at ih ⊢
        omega
    unfold sources x
    rw [generateSpec]
    apply Nat.le_trans (aux _ _)
    · apply Nat.add_le_add (polynomial n rs len c k)
      apply Nat.mul_le_mul_left
      simpa only [queries,List.length_map,List.length_range] using num
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have v := size i (List.mem_range.mp hi)
    rw [encEq] at v
    exact v
  have h := rippleBound (triangle (docs x)) []
  rw [triangleLength,show (docs x).length=3*n from parseDocs _ _,show ones [] = 0 from rfl] at h
  change 3*n*(3*n+1)/2 ≤ N at num
  omega

theorem suppliedBoot (q c k : Nat) (z : List Bool) (s : Config q) :
    let f := polyBound c k z.length
    (boot (bootTime f z) ⟨.seed,initTape (unaryFuel c z k ++ false::z),s⟩).work =
      resume f z s := by
  rw [fuelWord]
  rfl

def generatedDecision {q : Nat} (t : Table q) (c k n : Nat) (rs : List Vertex) (L R : List Cell) :=
  let x := Wire.input (3*n) rs
  let N := x.length
  let a := blank (3*N+2*polyBound c k (3*N)+2) L R
  let zs := generate x
  let b := spool t c k zs (prime q a) ⟨[],List.replicate (zs.length+1) none⟩
  let result := tapeCheck n N rs b.1
  (result.1,result.2.1,b.2.2+result.2.2)

theorem generatedSpec {q : Nat} (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let b := generatedDecision t c k n rs L R
    b.1 = batchTest t c k n rs ∧
    b.2.2 + ((sources c k x).map List.length).sum + ripple (triangle (docs x)) [] ≤
      (30*N+19)*N+13*polyBound (c*3^k) (k+1) N := by
  have same : generatedDecision t c k n rs L R = tapeDecision t c k n rs L R := by
    dsimp only [generatedDecision,tapeDecision]
    rw [generateSpec]
  intro x N b
  unfold b
  rw [same]
  obtain ⟨e,_,h⟩ := answerBound t c k n rs len L R
  obtain ⟨u,v⟩ := sourceSize c k n rs len
  refine ⟨e,?_⟩
  have eq : (30*N+19)*N = (27*N+16)*N+(3*N+1)*N+2*N := by grind
  rw [eq]
  unfold N x at *
  omega
#print axioms generateSpec
#print axioms suppliedBoot
#print axioms generatedSpec
end Slots.Graph.Machine

namespace Slots.Graph.Machine.Fuel
open Boundless.Problems.Reserve.MachineModel

def onesTape (i j : Nat) : Tape :=
  ⟨List.replicate i (some true) ++ [none],List.replicate j (some true) ++ [none]⟩

-- A head on the first blank after a word moves left to its leading blank,
-- then returns to the first symbol. The empty word is allowed.
def back : Nat → Tape → Tape
  | 0,a => a
  | f+1,a =>
    if a.right.head?.join = none then move a none true
    else back f (move a (some true) false)

theorem backSpec (i j : Nat) :
    back (i+1) (move (onesTape i j) (onesTape i j).right.head?.join false) =
      onesTape 0 (i+j) := by
  induction i generalizing j with
  | zero => cases j <;> simp [back,onesTape,move,List.replicate_succ]
  | succ i ih =>
    have step : move (onesTape (i+1) j) (onesTape (i+1) j).right.head?.join false =
        onesTape i (j+1) := by
      cases j <;> simp [onesTape,move,List.replicate_succ]
    rw [step,back]
    have h : (onesTape i (j+1)).right.head?.join = some true := by
      simp [onesTape,List.replicate_succ]
    specialize ih (j+1)
    rw [h,show i+(j+1)=i+1+j by omega] at ih
    simp only [h,reduceCtorEq,ite_false]
    exact ih

def push (a : Tape) := move a (some true) true
def copy (m : Nat) : Nat → Tape → Tape → Tape × Tape × Nat
  | 0,x,y => (x,y,0)
  | f+1,x,y =>
    if x.right.head?.join = none then
      (back (m+1) (move x none false),y,m+2)
    else
      let r := copy m f (push x) (push y)
      (r.1,r.2.1,r.2.2+2)

-- The source rewind is budgeted independently of the remaining forward scan.
def sink (k : Nat) : Tape := ⟨List.replicate k (some true) ++ [none],[]⟩

theorem copySpec (i j k m : Nat) (eq : i+j=m) :
    copy m (j+1) (onesTape i j) (sink k) =
      (onesTape 0 m,sink (k+j),m+2+2*j) := by
  induction j generalizing i k with
  | zero =>
    simp at eq
    subst m
    have h := backSpec i 0
    have a : (onesTape i 0).right.head?.join = none := rfl
    rw [a] at h
    simp [copy,a,h]
  | succ j ih =>
    have h : (onesTape i (j+1)).right.head?.join = some true := by
      simp [onesTape,List.replicate_succ]
    have a : push (onesTape i (j+1)) = onesTape (i+1) j := by
      simp [push,onesTape,move,List.replicate_succ]
    have b : push (sink k) = sink (k+1) := by
      simp [push,sink,move,List.replicate_succ]
    rw [copy]
    simp only [h,reduceCtorEq,ite_false,a,b,ih (i+1) (k+1) (by omega)]
    rw [show k+1+j=k+(j+1) by omega]
    congr 2 <;> omega

def repeatCopy (m : Nat) : Nat → Tape → Tape → Tape × Tape × Nat
  | 0,x,y => (x,y,0)
  | r+1,x,y =>
    let b := copy m (m+1) x y
    let c := repeatCopy m r b.1 b.2.1
    (c.1,c.2.1,b.2.2+c.2.2)

theorem repeatSpec (m r k : Nat) :
    repeatCopy m r (onesTape 0 m) (sink k) =
      (onesTape 0 m,sink (k+m*r),(3*m+2)*r) := by
  induction r generalizing k with
  | zero => simp [repeatCopy]
  | succ r ih =>
    rw [repeatCopy,copySpec 0 m k m (by omega)]
    simp only [ih,Nat.mul_succ]
    rw [show k+m+m*r = k+(m*r+m) by omega]
    congr 2 <;> omega

def expand (m r : Nat) (x : Tape) : Tape × Nat :=
  let b := repeatCopy m r x (sink 0)
  (back (m*r+1) (move b.2.1 none false),b.2.2+m*r+2)

theorem expandSpec (m r : Nat) :
    expand m r (onesTape 0 m) = (onesTape 0 (m*r),4*(m*r)+2*r+2) := by
  have h := backSpec (m*r) 0
  have a : (onesTape (m*r) 0).right.head?.join = none := rfl
  have e : move (sink (m*r)) none false = move (onesTape (m*r) 0) none false := rfl
  rw [a] at h
  unfold expand
  rw [repeatSpec]
  simp only [Nat.zero_add,e,h,Nat.add_zero]
  rw [Nat.add_mul,Nat.mul_assoc]
  congr 1 <;> omega

def produce (c : Nat) (z : List Bool) : Nat → Tape × Nat
  | 0 => (onesTape 0 c,0)
  | k+1 =>
    let prev := produce c z k
    let next := expand (polyBound c k z.length) (z.length+1) prev.1
    (next.1,prev.2+next.2)

theorem produceSpec (c : Nat) (z : List Bool) (k : Nat) :
    let b := produce c z k
    b.1 = onesTape 0 (polyBound c k z.length) ∧
    b.2 ≤ k*(4*polyBound c k z.length+2*z.length+4) := by
  induction k with
  | zero => simp [produce,polyBound]
  | succ k ih =>
    obtain ⟨e,h⟩ := ih
    have eq : polyBound c (k+1) z.length = polyBound c k z.length * (z.length+1) := by
      simp [polyBound,Nat.pow_succ,Nat.mul_assoc]
    have le : polyBound c k z.length ≤ polyBound c (k+1) z.length := by
      rw [eq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have u := Nat.mul_le_mul_left k
      (show 4*polyBound c k z.length+2*z.length+4 ≤ 4*polyBound c (k+1) z.length+2*z.length+4 by omega)
    simp only [produce,e,expandSpec,← eq]
    refine ⟨True.intro,?_⟩
    rw [Nat.succ_mul k]
    omega

theorem exactWord (c : Nat) (z : List Bool) (k : Nat) :
    (produce c z k).1 = stored [none] (unaryFuel c z k) := by
  rw [(produceSpec c z k).1,fuelWord]
  simp [onesTape,stored]

def copyCost (c k : Nat) (zs : List (List Bool)) :=
  (zs.map fun z => (produce c z k).2).sum

theorem sumCost (c k N : Nat) (zs : List (List Bool))
    (h : ∀ z ∈ zs, z.length ≤ 3*N) :
    copyCost c k zs ≤ k*(4*batchFuel zs c k + (6*N+4)*zs.length) := by
  induction zs with
  | nil => simp [copyCost,batchFuel]
  | cons z zs ih =>
    specialize ih (fun y hy => h y (by simp [hy]))
    have len := h z (by simp)
    have u := Nat.mul_le_mul_left k
      (show 4*polyBound c k z.length+2*z.length+4 ≤ 4*polyBound c k z.length+(6*N+4) by omega)
    have v := (produceSpec c z k).2
    simp only [copyCost,batchFuel,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [Nat.mul_succ (6*N+4),Nat.mul_add 4,
      show ∀ a b d e : Nat, a+b+(d+e) = (a+e)+(b+d) by intros; omega,Nat.mul_add k]
    exact Nat.add_le_add (Nat.le_trans v u) ih

theorem total (q : Nat) (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let b := generatedDecision t c k n rs L R
    let P := polyBound (c*3^k) (k+1) N
    b.1 = batchTest t c k n rs ∧
    b.2.2 + ((sources c k x).map List.length).sum + ripple (triangle (docs x)) [] +
      copyCost c k (generate x) ≤
      (30*N+19)*N + 13*P + k*(4*P+(6*N+4)*N) := by
  intro x N b P
  obtain ⟨ok,old⟩ := generatedSpec t c k n rs len L R
  refine ⟨ok,Nat.add_le_add old ?_⟩
  have eq : generate x = queries x (3*n) := generateSpec _ _
  rw [eq]
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have sub : ∀ z ∈ queries x (3*n), z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have h := size i (List.mem_range.mp hi)
    rw [encEq] at h
    exact h
  apply Nat.le_trans (sumCost c k N _ sub)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (Nat.mul_le_mul_left 4 (polynomial n rs len c k))
  apply Nat.mul_le_mul_left
  simpa only [queries,List.length_map,List.length_range] using count
#print axioms exactWord
#print axioms total
end Slots.Graph.Machine.Fuel

namespace Slots.Graph.Machine.Fuel
open Boundless.Problems.Reserve.MachineModel

inductive State where
  | emit | restore | test | returnQuery | returnWord | done

structure Machine where
  state : State
  src : Tape
  dst : Tape
  query : Tape

def retreat (x : Tape) := move x x.right.head?.join false

def transition (a : Machine) : Machine :=
  match a.state with
  | .emit =>
    if a.src.right.head?.join = none then ⟨.restore,retreat a.src,a.dst,a.query⟩
    else ⟨.emit,push a.src,push a.dst,a.query⟩
  | .restore =>
    if a.src.right.head?.join = none then ⟨.test,move a.src none true,a.dst,a.query⟩
    else ⟨.restore,retreat a.src,a.dst,a.query⟩
  | .test =>
    if a.query.right.head?.join = none then ⟨.returnQuery,a.src,a.dst,retreat a.query⟩
    else ⟨.emit,a.src,a.dst,move a.query a.query.right.head?.join true⟩
  | .returnQuery =>
    if a.query.right.head?.join = none then
      ⟨.returnWord,a.src,retreat a.dst,move a.query none true⟩
    else ⟨.returnQuery,a.src,a.dst,retreat a.query⟩
  | .returnWord =>
    if a.dst.right.head?.join = none then ⟨.done,a.src,move a.dst none true,a.query⟩
    else ⟨.returnWord,a.src,retreat a.dst,a.query⟩
  | .done => a

def ticks : Nat → Machine → Machine
  | 0,a => a
  | n+1,a => ticks n (transition a)

theorem plus (n m : Nat) (a : Machine) :
    ticks (n+m) a = ticks m (ticks n a) := by
  induction n generalizing a with
  | zero => simp [ticks]
  | succ n ih => rw [Nat.succ_add,ticks]; exact ih _

theorem emitTicks (i j k : Nat) (z : Tape) :
    ticks (j+1) ⟨.emit,onesTape i j,sink k,z⟩ =
      ⟨.restore,retreat (onesTape (i+j) 0),sink (k+j),z⟩ := by
  induction j generalizing i k with
  | zero => rfl
  | succ j ih =>
    have u : push (onesTape i (j+1)) = onesTape (i+1) j := by
      simp [push,onesTape,move,List.replicate_succ]
    have v : push (sink k) = sink (k+1) := by simp [push,sink,move,List.replicate_succ]
    have h : (onesTape i (j+1)).right.head?.join = some true := by
      simp [onesTape,List.replicate_succ]
    rw [ticks]
    simp only [transition,h,reduceCtorEq,ite_false,u,v,ih]
    rw [show i+1+j=i+(j+1) by omega,show k+1+j=k+(j+1) by omega]

theorem restoreTicks (i j : Nat) (d z : Tape) :
    ticks (i+1) ⟨.restore,retreat (onesTape i j),d,z⟩ =
      ⟨.test,onesTape 0 (i+j),d,z⟩ := by
  induction i generalizing j with
  | zero => cases j <;> simp [ticks,transition,retreat,onesTape,move,List.replicate_succ]
  | succ i ih =>
    have e : retreat (onesTape (i+1) j) = onesTape i (j+1) := by
      cases j <;> simp [retreat,onesTape,move,List.replicate_succ]
    have h : (onesTape i (j+1)).right.head?.join = some true := by
      simp [onesTape,List.replicate_succ]
    rw [ticks,e]
    simp only [transition,h,reduceCtorEq,ite_false,ih]
    rw [show i+(j+1)=i+1+j by omega]

theorem returnTicks (i j : Nat) (d z : Tape) :
    ticks (i+1) ⟨.returnWord,d,retreat (onesTape i j),z⟩ =
      ⟨.done,d,onesTape 0 (i+j),z⟩ := by
  induction i generalizing j with
  | zero => cases j <;> simp [ticks,transition,retreat,onesTape,move,List.replicate_succ]
  | succ i ih =>
    have e : retreat (onesTape (i+1) j) = onesTape i (j+1) := by
      cases j <;> simp [retreat,onesTape,move,List.replicate_succ]
    have h : (onesTape i (j+1)).right.head?.join = some true := by
      simp [onesTape,List.replicate_succ]
    rw [ticks,e]
    simp only [transition,h,reduceCtorEq,ite_false,ih]
    rw [show i+(j+1)=i+1+j by omega]

def view (xs ys : List Bool) := stored (xs.map some ++ [none]) ys

theorem rewindQuery (xs ys : List Bool) (s d : Tape) :
    ticks (xs.length+1) ⟨.returnQuery,s,d,retreat (view xs ys)⟩ =
      ⟨.returnWord,s,retreat d,view [] (xs.reverse ++ ys)⟩ := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons b xs ih =>
    have e : retreat (view (b::xs) ys) = view xs (b::ys) := by cases ys <;> rfl
    rw [List.length_cons,ticks,e,List.reverse_cons,List.append_assoc]
    exact ih (b::ys)

theorem repeatTicks (xs ys : List Bool) (m k : Nat) :
    ticks ((2*m+3)*(ys.length+1))
      ⟨.emit,onesTape 0 m,sink k,view xs ys⟩ =
      ⟨.returnQuery,onesTape 0 m,sink (k+m*(ys.length+1)),
        retreat (view (ys.reverse ++ xs) [])⟩ := by
  have pass (x : Tape) (j : Nat) :
      ticks (2*m+3) ⟨.emit,onesTape 0 m,sink j,x⟩ =
        transition ⟨.test,onesTape 0 m,sink (j+m),x⟩ := by
    rw [show 2*m+3 = (m+1+(m+1))+1 by omega,plus,plus (m+1) (m+1),
      emitTicks,Nat.zero_add,restoreTicks]
    rfl
  induction ys generalizing xs k with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.mul_one,pass,List.reverse_nil,List.nil_append]
    rfl
  | cons b ys ih =>
    rw [List.length_cons,Nat.mul_succ (2*m+3),Nat.add_comm _ (2*m+3),
      plus (2*m+3),pass]
    have e : transition ⟨.test,onesTape 0 m,sink (k+m),view xs (b::ys)⟩ =
        ⟨.emit,onesTape 0 m,sink (k+m),view (b::xs) ys⟩ := rfl
    rw [e,ih,List.reverse_cons,List.append_assoc,Nat.mul_succ m (ys.length+1),
      show k+m+m*(ys.length+1)=k+(m*(ys.length+1)+m) by omega]
    rfl

def duration (m r : Nat) := (2*m+3)*(r+1)+(r+1)+(m*(r+1)+1)

theorem finitePass (z : List Bool) (m : Nat) :
    ticks (duration m z.length) ⟨.emit,onesTape 0 m,sink 0,view [] z⟩ =
      ⟨.done,onesTape 0 m,onesTape 0 (m*(z.length+1)),view [] z⟩ := by
  unfold duration
  rw [plus,plus ((2*m+3)*(z.length+1)) (z.length+1),repeatTicks,
    List.append_nil,Nat.zero_add]
  have h := rewindQuery z.reverse [] (onesTape 0 m) (sink (m*(z.length+1)))
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  rw [h]
  exact returnTicks _ 0 _ _
#print axioms finitePass

def build (c : Nat) (z : List Bool) : Nat → Tape × Tape × Nat
  | 0 => (onesTape 0 c,view [] z,0)
  | k+1 =>
    let prev := build c z k
    let cost := duration (polyBound c k z.length) z.length
    let out := ticks cost ⟨.emit,prev.1,sink 0,prev.2.1⟩
    (out.dst,out.query,prev.2.2+cost)

theorem buildSpec (c : Nat) (z : List Bool) (k : Nat) :
    let b := build c z k
    b.1 = onesTape 0 (polyBound c k z.length) ∧ b.2.1 = view [] z ∧
    b.2.2 ≤ k*(3*polyBound c k z.length+4*z.length+5) := by
  induction k with
  | zero => simp [build,polyBound]
  | succ k ih =>
    obtain ⟨e,r,h⟩ := ih
    have eq : polyBound c (k+1) z.length = polyBound c k z.length * (z.length+1) := by
      simp [polyBound,Nat.pow_succ,Nat.mul_assoc]
    have le : polyBound c k z.length ≤ polyBound c (k+1) z.length := by
      rw [eq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have u := Nat.mul_le_mul_left k
      (show 3*polyBound c k z.length+4*z.length+5 ≤ 3*polyBound c (k+1) z.length+4*z.length+5 by omega)
    simp only [build,e,r,finitePass,← eq]
    refine ⟨True.intro,True.intro,?_⟩
    have dur : duration (polyBound c k z.length) z.length =
        3*polyBound c (k+1) z.length+4*z.length+5 := by
      unfold duration
      rw [Nat.add_mul,Nat.mul_assoc,← eq]
      omega
    rw [dur,Nat.succ_mul k]
    omega

theorem buildWord (c : Nat) (z : List Bool) (k : Nat) :
    (build c z k).1 = stored [none] (unaryFuel c z k) := by
  rw [(buildSpec c z k).1,fuelWord]
  simp [onesTape,stored]
def loopCost (c k : Nat) (zs : List (List Bool)) :=
  (zs.map fun z => (build c z k).2.2).sum

theorem loopSum (c k N : Nat) (zs : List (List Bool))
    (h : ∀ z ∈ zs, z.length ≤ 3*N) :
    loopCost c k zs ≤ k*(3*batchFuel zs c k + (12*N+5)*zs.length) := by
  induction zs with
  | nil => simp [loopCost,batchFuel]
  | cons z zs ih =>
    specialize ih (fun y hy => h y (by simp [hy]))
    have len := h z (by simp)
    have u := Nat.mul_le_mul_left k
      (show 3*polyBound c k z.length+4*z.length+5 ≤ 3*polyBound c k z.length+(12*N+5) by omega)
    have v := (buildSpec c z k).2.2
    simp only [loopCost,batchFuel,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [Nat.mul_succ (12*N+5),Nat.mul_add 3,
      show ∀ a b d e : Nat, a+b+(d+e) = (a+e)+(b+d) by intros; omega,Nat.mul_add k]
    exact Nat.add_le_add (Nat.le_trans v u) ih

theorem loopTotal (q : Nat) (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let b := generatedDecision t c k n rs L R
    let P := polyBound (c*3^k) (k+1) N
    b.1 = batchTest t c k n rs ∧
    b.2.2 + ((sources c k x).map List.length).sum + ripple (triangle (docs x)) [] +
      loopCost c k (generate x) ≤
      (30*N+19)*N + 13*P + k*(3*P+(12*N+5)*N) := by
  intro x N b P
  obtain ⟨ok,old⟩ := generatedSpec t c k n rs len L R
  refine ⟨ok,Nat.add_le_add old ?_⟩
  have eq : generate x = queries x (3*n) := generateSpec _ _
  rw [eq]
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have sub : ∀ z ∈ queries x (3*n), z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have h := size i (List.mem_range.mp hi)
    rw [encEq] at h
    exact h
  apply Nat.le_trans (loopSum c k N _ sub)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (Nat.mul_le_mul_left 3 (polynomial n rs len c k))
  apply Nat.mul_le_mul_left
  simpa only [queries,List.length_map,List.length_range] using count

#print axioms buildWord
#print axioms loopTotal
end Slots.Graph.Machine.Fuel

namespace Slots.Graph.Machine.Fuel
open Boundless.Problems.Reserve.MachineModel

def dest (k : Nat) (tail : List Cell) : Tape :=
  ⟨List.replicate k (some true) ++ [none],tail⟩

theorem emitOver (i j k : Nat) (z : Tape) (tail : List Cell) :
    ticks (j+1) ⟨.emit,onesTape i j,dest k tail,z⟩ =
      ⟨.restore,retreat (onesTape (i+j) 0),dest (k+j) (tail.drop j),z⟩ := by
  induction j generalizing i k tail with
  | zero => simp [ticks,transition,onesTape]
  | succ j ih =>
    have u : push (onesTape i (j+1)) = onesTape (i+1) j := by
      simp [push,onesTape,move,List.replicate_succ]
    have v : push (dest k tail) = dest (k+1) tail.tail := by
      simp [push,dest,move,List.replicate_succ]
    have h : (onesTape i (j+1)).right.head?.join = some true := by
      simp [onesTape,List.replicate_succ]
    rw [ticks]
    simp only [transition,h,reduceCtorEq,ite_false,u,v,ih]
    rw [show i+1+j=i+(j+1) by omega,show k+1+j=k+(j+1) by omega]
    cases tail <;> simp

theorem repeatOver (xs ys : List Bool) (m k : Nat) (tail : List Cell) :
    ticks ((2*m+3)*(ys.length+1))
      ⟨.emit,onesTape 0 m,dest k tail,view xs ys⟩ =
      ⟨.returnQuery,onesTape 0 m,dest (k+m*(ys.length+1)) (tail.drop (m*(ys.length+1))),
        retreat (view (ys.reverse ++ xs) [])⟩ := by
  have pass (x : Tape) (j : Nat) (l : List Cell) :
      ticks (2*m+3) ⟨.emit,onesTape 0 m,dest j l,x⟩ =
        transition ⟨.test,onesTape 0 m,dest (j+m) (l.drop m),x⟩ := by
    rw [show 2*m+3 = (m+1+(m+1))+1 by omega,plus,plus (m+1) (m+1),
      emitOver,Nat.zero_add,restoreTicks]
    rfl
  induction ys generalizing xs k tail with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.mul_one,pass,List.reverse_nil,List.nil_append]
    rfl
  | cons b ys ih =>
    rw [List.length_cons,Nat.mul_succ (2*m+3),Nat.add_comm _ (2*m+3),
      plus (2*m+3),pass]
    have e : transition ⟨.test,onesTape 0 m,dest (k+m) (tail.drop m),view xs (b::ys)⟩ =
        ⟨.emit,onesTape 0 m,dest (k+m) (tail.drop m),view (b::xs) ys⟩ := rfl
    rw [e,ih,List.reverse_cons,List.append_assoc,List.drop_drop,Nat.mul_succ m (ys.length+1),
      show k+m+m*(ys.length+1)=k+(m*(ys.length+1)+m) by omega,
      Nat.add_comm m (m*(ys.length+1))]
    rfl

theorem overwrite (z : List Bool) (m old : Nat) (le : old ≤ m) :
    ticks (duration m z.length) ⟨.emit,onesTape 0 m,onesTape 0 old,view [] z⟩ =
      ⟨.done,onesTape 0 m,onesTape 0 (m*(z.length+1)),view [] z⟩ := by
  let l := List.replicate old (some true : Cell) ++ [none]
  let M := m*(z.length+1)
  have tail : retreat (dest M (l.drop M)) = retreat (onesTape M 0) := by
    have h : old ≤ M := Nat.le_trans le (Nat.le_mul_of_pos_right _ (by omega))
    by_cases eq : old = M
    · have a : l.drop M = [none] := by
        unfold l; rw [← eq]; simp
      rw [a]; rfl
    have a : l.drop M = [] := List.drop_eq_nil_of_le (by simp [l]; omega)
    rw [a]; rfl
  rw [show onesTape 0 old = dest 0 l from rfl]
  unfold duration
  rw [plus,plus ((2*m+3)*(z.length+1)) (z.length+1),repeatOver,List.append_nil,Nat.zero_add]
  have h := rewindQuery z.reverse [] (onesTape 0 m) (dest M (l.drop M))
  rw [List.length_reverse,List.reverse_reverse,List.append_nil,tail] at h
  rw [h]
  exact returnTicks _ 0 _ _

-- At a pass boundary only the roles of the two heads change.
def dispatch : Nat × Machine → Nat × Machine
  | (0,⟨.done,s,d,z⟩) => (0,⟨.done,s,d,z⟩)
  | (k+1,⟨.done,s,d,z⟩) => (k,⟨.emit,d,s,z⟩)
  | (k,a) => (k,transition a)

def runPasses : Nat → Nat × Machine → Nat × Machine
  | 0,a => a
  | n+1,a => runPasses n (dispatch a)

theorem runPlus (n m : Nat) (a : Nat × Machine) :
    runPasses (n+m) a = runPasses m (runPasses n a) := by
  induction n generalizing a with
  | zero => simp [runPasses]
  | succ n ih => rw [Nat.succ_add,runPasses]; exact ih _

theorem doneStays (n : Nat) (s d z : Tape) :
    ticks n ⟨.done,s,d,z⟩ = ⟨.done,s,d,z⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem reachesDone (n k : Nat) (a : Machine) (s d z : Tape)
    (h : ticks n a = ⟨.done,s,d,z⟩) :
    ∃ j ≤ n, runPasses j (k,a) = (k,⟨.done,s,d,z⟩) := by
  induction n generalizing a with
  | zero => exact ⟨0,Nat.le_refl _,congrArg (fun x => (k,x)) h⟩
  | succ n ih =>
    obtain ⟨state,x,y,w⟩ := a
    cases state with
    | done =>
      rw [doneStays] at h
      exact ⟨0,Nat.zero_le _,congrArg (fun x => (k,x)) h⟩
    | _ =>
      rw [ticks] at h
      obtain ⟨j,le,e⟩ := ih _ h
      refine ⟨j+1,by omega,?_⟩
      cases k <;> exact e

theorem bounded (n : Nat) (a : Nat × Machine) : (runPasses n a).1 ≤ a.1 := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [runPasses]
    apply Nat.le_trans (ih _)
    obtain ⟨k,state,x,y,z⟩ := a
    cases k <;> cases state <;> simp [dispatch]

def boundary (m old : Nat) (z : List Bool) : Machine :=
  ⟨.done,onesTape 0 old,onesTape 0 m,view [] z⟩

theorem scheduled (k m old : Nat) (z : List Bool) (le : old ≤ m) :
    let M := polyBound m k z.length
    ∃ n ≤ k*(3*M+4*z.length+6), ∃ p ≤ M,
      runPasses n (k,boundary m old z) = (0,boundary M p z) := by
  induction k generalizing m old with
  | zero =>
    simp only [polyBound,Nat.pow_zero,Nat.mul_one]
    exact ⟨0,Nat.zero_le _,old,le,rfl⟩
  | succ k ih =>
    let b := m*(z.length+1)
    let M := polyBound b k z.length
    have mb : m ≤ b := Nat.le_mul_of_pos_right _ (by omega)
    have bm : b ≤ M := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have eq : polyBound m (k+1) z.length = M := by
      unfold M b polyBound
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm (z.length+1)]
    obtain ⟨j,h,e⟩ := reachesDone _ k _ _ _ _ (overwrite z m old le)
    obtain ⟨n,u,p,v,g⟩ := ih b m mb
    change n ≤ k*(3*M+4*z.length+6) at u
    have dur : duration m z.length = 3*b+4*z.length+5 := by
      unfold duration b
      rw [Nat.add_mul,Nat.mul_assoc]
      omega
    rw [eq]
    refine ⟨1+j+n,by rw [Nat.succ_mul k]; omega,p,v,?_⟩
    rw [runPlus,runPlus 1]
    change runPasses n (runPasses j (k,⟨.emit,onesTape 0 m,onesTape 0 old,view [] z⟩)) = _
    rw [e]
    exact g

def budget (c k : Nat) (z : List Bool) := k*(3*polyBound c k z.length+4*z.length+6)

theorem fixedSchedule (c k : Nat) (z : List Bool) :
    let out := runPasses (budget c k z) (k,boundary c 0 z)
    out.1 = 0 ∧ out.2.state = .done ∧ out.2.query = view [] z ∧
    out.2.dst = stored [none] (unaryFuel c z k) := by
  obtain ⟨n,h,p,_,e⟩ := scheduled k c 0 z (Nat.zero_le _)
  have idle (i : Nat) (a b : Nat) :
      runPasses i (0,boundary a b z) = (0,boundary a b z) := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  change n ≤ budget c k z at h
  rw [← Nat.add_sub_of_le h,runPlus,e,idle]
  simp [boundary,onesTape,stored,fuelWord]

def scheduleCost (c k : Nat) (zs : List (List Bool)) := (zs.map (budget c k)).sum
theorem scheduleSum (c k N : Nat) (zs : List (List Bool))
    (h : ∀ z ∈ zs, z.length ≤ 3*N) :
    scheduleCost c k zs ≤ k*(3*batchFuel zs c k + (12*N+6)*zs.length) := by
  induction zs with
  | nil => simp [scheduleCost,batchFuel]
  | cons z zs ih =>
    specialize ih (fun y hy => h y (by simp [hy]))
    have len := h z (by simp)
    have u := Nat.mul_le_mul_left k
      (show 3*polyBound c k z.length+4*z.length+6 ≤ 3*polyBound c k z.length+(12*N+6) by omega)
    simp only [scheduleCost,batchFuel,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [Nat.mul_succ (12*N+6),Nat.mul_add 3,
      show ∀ a b d e : Nat, a+b+(d+e) = (a+e)+(b+d) by intros; omega,Nat.mul_add k]
    exact Nat.add_le_add u ih

theorem scheduleTotal (q : Nat) (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let b := generatedDecision t c k n rs L R
    let P := polyBound (c*3^k) (k+1) N
    b.1 = batchTest t c k n rs ∧
    b.2.2 + ((sources c k x).map List.length).sum + ripple (triangle (docs x)) [] +
      scheduleCost c k (generate x) ≤
      (30*N+19)*N + 13*P + k*(3*P+(12*N+6)*N) := by
  intro x N b P
  obtain ⟨ok,old⟩ := generatedSpec t c k n rs len L R
  refine ⟨ok,Nat.add_le_add old ?_⟩
  have eq : generate x = queries x (3*n) := generateSpec _ _
  rw [eq]
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have sub : ∀ z ∈ queries x (3*n), z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have h := size i (List.mem_range.mp hi)
    rw [encEq] at h
    exact h
  apply Nat.le_trans (scheduleSum c k N _ sub)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (Nat.mul_le_mul_left 3 (polynomial n rs len c k))
  apply Nat.mul_le_mul_left
  simpa only [queries,List.length_map,List.length_range] using count


#print axioms fixedSchedule
#print axioms scheduleTotal
end Slots.Graph.Machine.Fuel

namespace Slots.Graph.Machine.Fuel
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

-- The budget head reads the scheduler output. The query head stays parked
-- until the budget head reaches its trailing blank.
structure Dual (q : Nat) where
  word : Tape
  reader : Loader q

def feed (a : Dual q) : Dual q :=
  let b := a.reader
  match b.phase with
  | .budget =>
    if a.word.right.head?.join = some true then
      ⟨move a.word none true,⟨.extra,b.source,setupStep .fuel b.work⟩⟩
    else ⟨a.word,⟨.copy,b.source,b.work⟩⟩
  | _ => ⟨a.word,pulse b⟩

def readBoth : Nat → Dual q → Dual q
  | 0,a => a
  | n+1,a => readBoth n (feed a)

theorem readAdd (n m : Nat) (a : Dual q) :
    readBoth (n+m) a = readBoth m (readBoth n a) := by
  induction n generalizing a with
  | zero => simp [readBoth]
  | succ n ih => rw [Nat.succ_add,readBoth]; exact ih _

theorem readFuel (f : Nat) (l : List Cell) (z : Tape) (a : Config q) :
    readBoth (2*f+1) ⟨stored l (List.replicate f true),⟨.budget,z,a⟩⟩ =
      ⟨⟨List.replicate f none ++ l,[none]⟩,⟨.copy,z,setupRun (fuelOps f) a⟩⟩ := by
  induction f generalizing l a with
  | zero => rfl
  | succ f ih =>
    rw [show 2*(f+1)+1=2*f+1+1+1 by omega,readBoth,readBoth]
    rw [List.replicate_succ (n:=f) (a:=true)]
    have e : fuelOps (f+1) = .fuel :: .extra :: fuelOps f := by
      simp [fuelOps,List.replicate_succ]
    rw [e,setupRun,setupRun,List.replicate_succ',List.append_assoc]
    exact ih (none::l) (setupStep .extra (setupStep .fuel a))

theorem readQuery (z : List Bool) (x : Cell) (xs : List Cell) (a : Config q) (w : Tape) :
    readBoth (2*z.length+1) ⟨w,⟨.copy,stored (x::xs) z,a⟩⟩ =
      ⟨w,⟨.back,⟨xs,x::List.replicate (z.length+1) none⟩,setupRun (writeOps z) a⟩⟩ := by
  induction z generalizing x xs a with
  | nil => rfl
  | cons y ys ih =>
    have e : writeOps (y::ys) = Setup.put y :: (writeOps ys ++ [.rewind]) := by
      simp [writeOps,List.replicate_succ',List.append_assoc]
    rw [e,setupRun,setupAppend,List.length_cons,
        show 2*(ys.length+1)+1 = (2*ys.length+1+1)+1 by omega,readBoth,
        readAdd (2*ys.length+1) 1]
    change readBoth 1 (readBoth (2*ys.length+1)
      ⟨w,⟨.copy,stored (some y::x::xs) ys,setupStep (.put y) a⟩⟩) = _
    rw [ih,List.replicate_succ (n:=ys.length+1)]
    rfl

def directStart (c k : Nat) (z : List Bool) (a : Config q) :=
  let r := (runPasses (budget c k z) (k,boundary c 0 z)).2
  (readBoth (bootTime (polyBound c k z.length) z) ⟨r.dst,⟨.seed,r.query,a⟩⟩).reader.work

theorem directSpec (c k : Nat) (z : List Bool) (a : Config q) :
    directStart c k z a = resume (polyBound c k z.length) z a := by
  obtain ⟨_,_,u,v⟩ := fixedSchedule c k z
  unfold directStart
  dsimp only at u v ⊢
  rw [u,v,fuelWord]
  let f := polyBound c k z.length
  have e : bootTime f z = ((2*f+1+(2*z.length+1))+1)+1+1 := by unfold bootTime; omega
  unfold resume
  rw [e,readBoth,readBoth,readAdd (2*f+1+(2*z.length+1)) 1,readAdd (2*f+1),
    boot,boot,bootAdd (2*f+1+(2*z.length+1)) 1,bootAdd (2*f+1)]
  let s := setupStep .first (setupStep .seed a)
  change (readBoth 1 (readBoth (2*z.length+1) (readBoth (2*f+1)
    ⟨stored [none] (List.replicate f true),⟨.budget,stored [none] z,s⟩⟩))).reader.work =
    (boot 1 (boot (2*z.length+1) (boot (2*f+1)
    ⟨.budget,⟨[],(List.replicate f true ++ false::z).map some⟩,s⟩))).work
  rw [readFuel,readQuery,budgetPhase,copyPhase]
  rfl

def directQuery (t : Table q) (c k : Nat) (z : List Bool) (a : Config q) : Bool × Config q :=
  let f := polyBound c k z.length
  let b := clocked t (limit f z) (directStart c k z a)
  let ans := match b.mode with | .done bit => bit | _ => false
  (ans,{b with mode := .sim 0, timer := seekMark f b.timer})

def directSpool (t : Table q) (c k : Nat) : List (List Bool) → Config q → Tape → Tape × Config q × Nat
  | [],s,a => (a,s,0)
  | z::zs,s,a =>
    let f := polyBound c k z.length
    let b := directQuery t c k z s
    let r := directSpool t c k zs b.2 (move a (some b.1) true)
    (move r.1 r.1.right.head?.join false,r.2.1,
      bootTime f z + limit f z + f + 3 + budget c k z + r.2.2)

theorem directSpoolSpec (t : Table q) (c k : Nat) (zs : List (List Bool)) (a : Config q) (y : Tape) :
    let b := spool t c k zs a y
    directSpool t c k zs a y = (b.1,b.2.1,b.2.2 + scheduleCost c k zs) := by
  induction zs generalizing a y with
  | nil => rfl
  | cons z zs ih =>
    have e : directQuery t c k z a = reuseQuery t (polyBound c k z.length) z a := by
      unfold directQuery
      rw [directSpec]
      rfl
    simp only [directSpool,spool,e,ih,scheduleCost,List.map_cons,List.sum_cons]
    congr 2 <;> omega

def directDecision (t : Table q) (c k n : Nat) (rs : List Vertex) (L R : List Cell) :=
  let x := Wire.input (3*n) rs
  let N := x.length
  let a := blank (3*N+2*polyBound c k (3*N)+2) L R
  let zs := generate x
  let b := directSpool t c k zs (prime q a) ⟨[],List.replicate (zs.length+1) none⟩
  let result := tapeCheck n N rs b.1
  (result.1,result.2.1,b.2.2+result.2.2)

theorem directBatch (t : Table q) (c k n : Nat) (rs : List Vertex)
    (len : rs.length=2*n) (L R : List Cell) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let P := polyBound (c*3^k) (k+1) N
    let out := directDecision t c k n rs L R
    out.1 = batchTest t c k n rs ∧
    out.2.1 = stored [] (execute t c k (queries x (3*n))).1 ∧
    out.2.2 ≤ (27*N+16)*N+12*P + k*(3*P+(12*N+6)*N) := by
  intro x N P out
  have eq : out = ((tapeDecision t c k n rs L R).1,(tapeDecision t c k n rs L R).2.1,
      (tapeDecision t c k n rs L R).2.2 + scheduleCost c k (queries x (3*n))) := by
    dsimp only [out,directDecision,tapeDecision]
    rw [generateSpec,directSpoolSpec]
    dsimp only
    rw [Nat.add_right_comm _ (scheduleCost c k (queries x (3*n)))]
  obtain ⟨a,b,h⟩ := answerBound t c k n rs len L R
  rw [eq]
  refine ⟨a,b,Nat.add_le_add h ?_⟩
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have sub : ∀ z ∈ queries x (3*n), z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have g := size i (List.mem_range.mp hi)
    rw [encEq] at g
    exact g
  apply Nat.le_trans (scheduleSum c k N _ sub)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (Nat.mul_le_mul_left 3 (polynomial n rs len c k))
  apply Nat.mul_le_mul_left
  simpa only [queries,List.length_map,List.length_range] using count
#print axioms directSpec
#print axioms directBatch
end Slots.Graph.Machine.Fuel

namespace Slots.Graph.Machine.Fuel
open Boundless.Problems.Reserve.MachineModel
theorem fpDirect (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      let N := x.length
      let P := polyBound (c*3^k) (k+1) N
      let out := directDecision t c k n rs [] []
      out.2.2 ≤ (27*N+16)*N+12*P + k*(3*P+(12*N+6)*N) ∧
      (out.1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpBatch (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  obtain ⟨e,_,u⟩ := directBatch t c k n rs len [] []
  refine ⟨u,?_⟩
  rw [e]
  exact (h n hn L pos incL rs len inc dist sol).2
#print axioms fpDirect
end Slots.Graph.Machine.Fuel

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel

def table : Table 2 := fun s x _ =>
  if s=0 then
    if x=some true then .step 0 (some false) true else .step 1 (some true) false
  else if s=1 then
    if x=none then .step 2 none true else .step 1 x false
  else .accept

def outcome (f : Nat) (s : Fin 3) (a : Tape) :=
  (counted table f s a,finishTape table f s a)

theorem one (f : Nat) (s next : Fin 3) (a : Tape) (w : Cell) (dir : Bool)
    (h : table s a.right.head?.join false = .step next w dir) :
    outcome (f+1) s a = let b := outcome f next (move a w dir)
                        ((b.1.1,b.1.2+1),b.2) := by
  simp only [outcome,counted,finishTape,h]

def digits (i : Nat) (bs : List Bool) : Tape :=
  ⟨List.replicate i (some false) ++ [none],bs.map some⟩

def before (i : Nat) (bs : List Bool) : Tape :=
  ⟨(List.replicate i (some false) ++ [none]).tail,
    (List.replicate i (some false) ++ [none]).head?.join :: bs.map some⟩

theorem rewind (i extra : Nat) (bs : List Bool) :
    outcome (extra+(i+2)) 1 (before i bs) =
      ((true,i+2),digits 0 (List.replicate i false ++ bs)) := by
  induction i generalizing bs with
  | zero =>
    rw [show extra+(0+2)=extra+1+1 by omega,one _ _ 2 _ none true rfl]
    rfl
  | succ i ih =>
    rw [show extra+(i+1+2)=extra+(i+2)+1 by omega,
      one _ _ 1 _ (some false) false (by simp [table,before,List.replicate_succ])]
    rw [show move (before (i+1) bs) (some false) false = before i (false::bs) by
          simp [move,before,List.replicate_succ],ih,List.replicate_succ']
    simp

theorem increment (bs : List Bool) (i extra : Nat) :
    outcome (extra+(2*touches bs+i+1)) 0 (digits i bs) =
      ((true,2*touches bs+i+1),digits 0 (List.replicate i false ++ bump bs)) := by
  induction bs generalizing i with
  | nil =>
    rw [touches,show extra+(2*1+i+1)=extra+(i+2)+1 by omega,
      one _ _ 1 _ (some true) false rfl,
      show move (digits i []) (some true) false = before i [true] from rfl,rewind]
    simp [bump,Nat.add_comm]
  | cons b xs ih =>
    cases b with
    | false =>
      rw [touches,show extra+(2*1+i+1)=extra+(i+2)+1 by omega,
        one _ _ 1 _ (some true) false rfl,
        show move (digits i (false::xs)) (some true) false = before i (true::xs) from rfl,rewind]
      simp [bump,Nat.add_comm]
    | true =>
      rw [touches,show extra+(2*(touches xs+1)+i+1)=extra+(2*touches xs+(i+1)+1)+1 by omega,
        one _ _ 0 _ (some false) true rfl,
        show move (digits i (true::xs)) (some false) true = digits (i+1) xs by
          simp [digits,move,List.replicate_succ],ih,List.replicate_succ']
      simp [bump]
      omega

theorem uniform (bs : List Bool) :
    outcome (2*bs.length+3) 0 (digits 0 bs) = ((true,2*touches bs+1),digits 0 (bump bs)) := by
  have h : touches bs ≤ bs.length+1 := by
    induction bs with
    | nil => decide
    | cons b xs ih => cases b <;> simp [touches] <;> omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
    (show 2*touches bs+0+1 ≤ 2*bs.length+3 by omega)
  rw [hk,Nat.add_comm]
  simpa using increment bs 0 k

def tapeQueries (x : List Bool) : List Unit → Tape → List (List Bool) × Nat
  | [],_ => ([],0)
  | _::xs,a =>
    let b := outcome (2*a.right.length+3) 0 a
    let r := tapeQueries x xs b.2
    ((x.map (fun _ => true) ++ [false] ++ x ++ a.right.filterMap id)::r.1,b.1.2+r.2)

theorem tapeSpec (x : List Bool) (l : List Unit) (bs : List Bool) :
    tapeQueries x l (digits 0 bs) = (makeQueries x l bs,2*ripple l bs+l.length) := by
  induction l generalizing bs with
  | nil => rfl
  | cons u xs ih =>
    have h : (digits 0 bs).right.filterMap id = bs := by
      change (bs.map some).filterMap id = bs
      induction bs with
      | nil => rfl
      | cons b xs hi => exact congrArg (List.cons b) hi
    rw [tapeQueries,h,show (digits 0 bs).right.length = bs.length by simp [digits],uniform]
    simp only [ih,makeQueries,ripple,List.length_cons,Prod.mk.injEq,true_and]
    omega

theorem batch (n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let x := Wire.input (3*n) rs
    let r := tapeQueries x (triangle (docs x)) (digits 0 [])
    r.1 = queries x (3*n) ∧ r.2 ≤ 5*x.length := by
  let x := Wire.input (3*n) rs
  have h := rippleBound (triangle (docs x)) []
  have num := (Wire.queryBounds n rs len).1
  dsimp only
  rw [tapeSpec]
  refine ⟨generateSpec _ _,?_⟩
  change 2*ripple (triangle (docs x)) [] + (triangle (docs x)).length ≤ 5*x.length
  rw [triangleLength,parseDocs] at h ⊢
  rw [show ones [] = 0 from rfl] at h
  change 3*n*(3*n+1)/2 ≤ x.length at num
  omega

#print axioms increment
#print axioms batch
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

-- Issue each query immediately, retaining only the current index between calls.
def stream (t : Table q) (c k : Nat) (x : List Bool) :
    List Unit → Tape → Config q → Tape → Tape × Config q × Nat
  | [],_,s,a => (a,s,0)
  | _::xs,i,s,a =>
    let z := x.map (fun _ => true) ++ [false] ++ x ++ i.right.filterMap id
    let f := polyBound c k z.length
    let b := directQuery t c k z s
    let j := outcome (2*i.right.length+3) 0 i
    let r := stream t c k x xs j.2 b.2 (move a (some b.1) true)
    (move r.1 r.1.right.head?.join false,r.2.1,
      bootTime f z + limit f z + f + 3 + budget c k z + j.1.2 + r.2.2)

theorem fusion (t : Table q) (c k : Nat) (x : List Bool) (l : List Unit)
    (i : Tape) (s : Config q) (a : Tape) :
    let z := tapeQueries x l i
    let r := directSpool t c k z.1 s a
    stream t c k x l i s a = (r.1,r.2.1,r.2.2+z.2) := by
  induction l generalizing i s a with
  | nil => rfl
  | cons u xs ih =>
    simp only [stream,tapeQueries,directSpool,ih]
    congr 2 <;> omega

def decideStream (t : Table q) (c k n : Nat) (rs : List Vertex) :=
  let x := Wire.input (3*n) rs
  let N := x.length
  let a := blank (3*N+2*polyBound c k (3*N)+2) [] []
  let l := triangle (docs x)
  let b := stream t c k x l (digits 0 []) (prime q a) ⟨[],List.replicate (l.length+1) none⟩
  let result := tapeCheck n N rs b.1
  (result.1,result.2.1,b.2.2+result.2.2)

theorem streamEq (t : Table q) (c k n : Nat) (rs : List Vertex) :
    let x := Wire.input (3*n) rs
    let d := directDecision t c k n rs [] []
    decideStream t c k n rs =
      (d.1,d.2.1,d.2.2+(tapeQueries x (triangle (docs x)) (digits 0 [])).2) := by
  let x := Wire.input (3*n) rs
  have h : (generate x).length = (triangle (docs x)).length := by
    rw [generateSpec,triangleLength,parseDocs]
    simp [queries]
  dsimp only [decideStream,directDecision]
  rw [fusion,h]
  dsimp only
  rw [show (tapeQueries x (triangle (docs x)) (digits 0 [])).1 = generate x by
        rw [tapeSpec]; rfl]
  rw [Nat.add_right_comm _ (tapeQueries x (triangle (docs x)) (digits 0 [])).2]
theorem fpStream (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      let N := x.length
      let P := polyBound (c*3^k) (k+1) N
      let out := decideStream t c k n rs
      out.2.2 ≤ (27*N+21)*N+12*P + k*(3*P+(12*N+6)*N) ∧
      (out.1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpDirect (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  obtain ⟨bound,ok⟩ := h n hn L pos incL rs len inc dist sol
  have extra := (batch n rs len).2
  dsimp only
  rw [streamEq]
  refine ⟨?_,ok⟩
  dsimp only
  apply Nat.le_trans (Nat.add_le_add bound extra)
  simp only [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  omega

#print axioms fusion
#print axioms fpStream
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel

-- Copy from the scanned cell until the first blank. The unary pass emits the length prefix.
def forward (unary : Bool) : Nat → Tape → Tape → Tape × Tape
  | 0,s,d => (s,d)
  | f+1,s,d =>
    match s.right.head?.join with
    | none => (s,d)
    | some b => forward unary f (move s (some b) true) (move d (some (unary || b)) true)

def endAt (xs : List Bool) : Tape := ⟨xs.map some ++ [none],[]⟩

theorem pass (u : Bool) (xs ys zs : List Bool) :
    forward u (ys.length+1) (view xs ys) (endAt zs) =
    (view (ys.reverse ++ xs) [],endAt ((ys.map (fun b => u || b)).reverse ++ zs)) := by
  induction ys generalizing xs zs with
  | nil => rfl
  | cons b ys ih =>
    rw [List.length_cons,forward]
    change forward u (ys.length+1) (view (b::xs) ys) (endAt ((u || b)::zs)) = _
    rw [ih]
    simp

def reset (n : Nat) (a : Tape) :=
  (ticks (n+1) ⟨.returnQuery,a,a,retreat a⟩).query

theorem resetEnd (xs : List Bool) :
    reset xs.length (endAt xs) = view [] xs.reverse := by
  unfold reset
  rw [show retreat (endAt xs) = retreat (view xs []) from rfl,rewindQuery]
  simp

theorem resetSrc (xs : List Bool) :
    reset xs.length (view xs.reverse []) = view [] xs := by
  unfold reset
  rw [← List.length_reverse (as := xs),rewindQuery]
  simp

def assemble (n m : Nat) (s i : Tape) :=
  let a := forward true (n+1) s (endAt [])
  let b := forward false (n+1) (reset n a.1) (move a.2 (some false) true)
  let d := forward false (m+1) i b.2
  (reset n b.1,reset m d.1,reset (n+1+n+m) d.2)

theorem assembled (x bs : List Bool) :
    assemble x.length bs.length (view [] x) (view [] bs) =
    (view [] x,view [] bs,view [] (x.map (fun _ => true) ++ [false] ++ x ++ bs)) := by
  unfold assemble
  simp only [pass,List.append_nil,resetSrc]
  rw [show move (endAt (x.map (fun b => true || b)).reverse) (some false) true =
        endAt (false::(x.map (fun b => true || b)).reverse) from rfl]
  simp only [pass,List.append_nil,resetSrc]
  simp
  generalize h : bs.reverse ++ (x.reverse ++ false :: (x.map (fun _ => true)).reverse) = w
  have hw := congrArg List.length h
  simp at hw
  rw [show x.length+1+x.length+bs.length = w.length by omega,resetEnd,← h]
  simp

#print axioms assembled
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def copiedStart (c k n m : Nat) (s i : Tape) (a : Config q) :=
  let z := (assemble n m s i).2.2
  let len := n+1+n+m
  let f := polyBound c k len
  let r := (runPasses (k*(3*f+4*len+6)) (k,⟨.done,onesTape 0 0,onesTape 0 c,z⟩)).2
  (readBoth (2*f+2*len+5) ⟨r.dst,⟨.seed,r.query,a⟩⟩).reader.work

theorem copiedSpec (c k : Nat) (x bs : List Bool) (a : Config q) :
    let z := x.map (fun _ => true) ++ [false] ++ x ++ bs
    copiedStart c k x.length bs.length (view [] x) (view [] bs) a =
      resume (polyBound c k z.length) z a := by
  intro z
  rw [← directSpec]
  unfold copiedStart
  rw [assembled,show x.length+1+x.length+bs.length = z.length by simp [z,Nat.add_assoc]; omega]
  rfl

-- Three forward scans (including blank tests), delimiter, four retreats and rewinds.
def copyTicks (n m : Nat) :=
  (n+1)+(n+1)+(m+1)+1+(n+2)+(n+2)+(m+2)+(n+1+n+m+2)

theorem copyBatch (n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let x := Wire.input (3*n) rs
    let l := List.range (3*n*(3*n+1)/2)
    (l.map (fun j => copyTicks x.length (binary j).length)).sum ≤
      (9*x.length+10)*x.length := by
  intro x l
  obtain ⟨num,size⟩ := Wire.queryBounds n rs len
  have aux (ys : List Nat) (h : ∀ j ∈ ys, j < 3*n*(3*n+1)/2) :
      (ys.map (fun j => copyTicks x.length (binary j).length)).sum ≤
        (9*x.length+10)*ys.length := by
    induction ys with
    | nil => simp
    | cons j ys ih =>
      have u := size j (h j (by simp))
      rw [encEq] at u
      change (pair x (binary j)).length ≤ 3*x.length at u
      simp only [pair,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at u
      have v := ih (fun i hi => h i (List.mem_cons_of_mem j hi))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      unfold copyTicks at *
      omega
  exact Nat.le_trans (aux l (fun _ h => List.mem_range.mp h))
    (Nat.mul_le_mul_left _ (by simpa only [l,List.length_range] using num))

#print axioms copiedSpec
#print axioms copyBatch
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def issue (t : Table q) (c k n m : Nat) (src idx : Tape) (a : Config q) : Bool × Config q :=
  let len := n+1+n+m
  let f := polyBound c k len
  let b := clocked t (5*len+9*f+8) (copiedStart c k n m src idx a)
  let ans := match b.mode with | .done bit => bit | _ => false
  (ans,{b with mode := .sim 0, timer := seekMark f b.timer})

theorem issueEq (t : Table q) (c k : Nat) (x bs : List Bool) (s : Config q) :
    issue t c k x.length bs.length (view [] x) (view [] bs) s =
      directQuery t c k (x.map (fun _ => true) ++ [false] ++ x ++ bs) s := by
  unfold issue directQuery
  simp only [copiedSpec,directSpec,limit,List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.zero_add]

def charge (c k n m : Nat) :=
  let len := n+1+n+m
  let f := polyBound c k len
  (2*f+2*len+5)+(5*len+9*f+8)+f+3+k*(3*f+4*len+6)

def drive (t : Table q) (c k n : Nat) (src : Tape) :
    List Unit → Tape → Config q → Tape → Tape × Config q × Nat
  | [],_,s,a => (a,s,0)
  | _::xs,i,s,a =>
    let m := i.right.length
    let b := issue t c k n m src {i with right := i.right ++ [none]} s
    let j := outcome (2*m+3) 0 i
    let r := drive t c k n src xs j.2 b.2 (move a (some b.1) true)
    (move r.1 r.1.right.head?.join false,r.2.1,
      charge c k n m + j.1.2 + r.2.2 + copyTicks n m)

def fees (n i count : Nat) :=
  ((List.range count).map (fun j => copyTicks n (binary (i+j)).length)).sum

theorem feesStep (n i count : Nat) :
    fees n i (count+1) = copyTicks n (binary i).length + fees n (i+1) count := by
  unfold fees
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,Nat.add_zero]
  congr 2
  apply List.map_congr_left
  intro j _
  simp [Nat.add_assoc,Nat.add_comm 1]

theorem driveEq (t : Table q) (c k : Nat) (x : List Bool) (l : List Unit)
    (i : Nat) (s : Config q) (a : Tape) :
    let r := stream t c k x l (digits 0 (binary i)) s a
    drive t c k x.length (view [] x) l (digits 0 (binary i)) s a =
      (r.1,r.2.1,r.2.2+fees x.length i l.length) := by
  induction l generalizing i s a with
  | nil => rfl
  | cons u xs ih =>
    have filt (bs : List Bool) : (digits 0 bs).right.filterMap id = bs := by
      induction bs with
      | nil => rfl
      | cons b ys hi => exact congrArg (List.cons b) hi
    have len : (digits 0 (binary i)).right.length = (binary i).length := by simp [digits]
    have pad : {digits 0 (binary i) with right := (digits 0 (binary i)).right ++ [none]} =
        view [] (binary i) := rfl
    simp only [drive,stream,filt,len,pad,issueEq,uniform,bumpBinary,ih,List.length_cons,feesStep]
    simp only [charge,bootTime,limit,budget,List.length_append,List.length_map,List.length_cons,
      List.length_nil,Nat.zero_add]
    congr 2 <;> omega

def integrated (t : Table q) (c k n : Nat) (rs : List Vertex) :=
  let x := Wire.input (3*n) rs
  let N := x.length
  let a := blank (3*N+2*polyBound c k (3*N)+2) [] []
  let l := triangle (docs x)
  let b := drive t c k x.length (view [] x) l (digits 0 []) (prime q a) ⟨[],List.replicate (l.length+1) none⟩
  let result := tapeCheck n N rs b.1
  (result.1,result.2.1,b.2.2+result.2.2)


theorem integratedEq (t : Table q) (c k n : Nat) (rs : List Vertex) :
    let x := Wire.input (3*n) rs
    let r := decideStream t c k n rs
    integrated t c k n rs =
      (r.1,r.2.1,r.2.2+fees x.length 0 (3*n*(3*n+1)/2)) := by
  dsimp only [integrated,decideStream]
  rw [show digits 0 [] = digits 0 (binary 0) by rw [binary],driveEq]
  dsimp only
  rw [triangleLength,parseDocs,Nat.add_right_comm _ (fees _ _ _)]

theorem fpIntegrated (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      let N := x.length
      let P := polyBound (c*3^k) (k+1) N
      let out := integrated t c k n rs
      out.2.2 ≤ (36*N+31)*N+12*P + k*(3*P+(12*N+6)*N) ∧
      (out.1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpStream (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  obtain ⟨bound,ok⟩ := h n hn L pos incL rs len inc dist sol

  have extra := copyBatch n rs len
  dsimp only
  rw [integratedEq]
  refine ⟨?_,ok⟩
  simp only [fees,Nat.zero_add]
  apply Nat.le_trans (Nat.add_le_add bound extra)
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

#print axioms driveEq
#print axioms fpIntegrated
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

theorem blankInvariant (f : Nat) (i d : Tape) :
    (forward false f {i with right := i.right ++ [none]} d).2 =
    (forward false f i d).2 := by
  induction f generalizing i d with
  | zero => rfl
  | succ f ih =>
    obtain ⟨l,r⟩ := i
    cases r with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none => rfl
      | some b => exact ih ⟨some b::l,xs⟩ (move d (some b) true)

theorem rawIssue (t : Table q) (c k n m : Nat) (src i : Tape) (s : Config q) :
    issue t c k n m src {i with right := i.right ++ [none]} s =
      issue t c k n m src i s := by
  simp only [issue,copiedStart,assemble,blankInvariant]

def guarded (t : Table q) (c k n : Nat) (src : Tape) :
    Nat → Tape → Tape → Config q → Tape → Tape × Config q × Nat
  | 0,_,_,s,a => (a,s,0)
  | f+1,g,i,s,a =>
    if g.right.head?.join = some true then
      let m := i.right.length
      let b := issue t c k n m src i s
      let j := outcome (2*m+3) 0 i
      let r := guarded t c k n src f (move g none true) j.2 b.2 (move a (some b.1) true)
      (move r.1 r.1.right.head?.join false,r.2.1,
        charge c k n m + j.1.2 + r.2.2 + copyTicks n m + 1)
    else (a,s,1)

theorem guardEq (t : Table q) (c k n : Nat) (src : Tape) (l : List Unit)
    (f : Nat) (h : l.length < f) (L : List Cell) (i : Tape) (s : Config q) (a : Tape) :
    let b := drive t c k n src l i s a
    guarded t c k n src f (stored L (List.replicate l.length true)) i s a =
      (b.1,b.2.1,b.2.2+l.length+1) := by
  induction l generalizing f L i s a with
  | nil => cases f with
    | zero => omega
    | succ f => rfl
  | cons u xs ih =>
    cases f with
    | zero => omega
    | succ f =>
      have lt : xs.length < f := by simpa using h
      have step : move (stored L (List.replicate (xs.length+1) true)) none true =
          stored (none::L) (List.replicate xs.length true) := by
        simp [move,stored,List.replicate_succ]
      have test : (stored L (List.replicate (xs.length+1) true)).right.head?.join =
          some true := by simp [stored,List.replicate_succ]
      simp only [guarded,List.length_cons,test,ite_true,step,ih f lt,drive,rawIssue]
      congr 2 <;> omega

def guardDecision (t : Table q) (c k n : Nat) (rs : List Vertex) :=
  let x := Wire.input (3*n) rs
  let N := x.length
  let a := blank (3*N+2*polyBound c k (3*N)+2) [] []
  let l := triangle (docs x)
  let b := guarded t c k N (view [] x) (N+1) (stored [] (List.replicate l.length true)) (digits 0 []) (prime q a) ⟨[],List.replicate (l.length+1) none⟩
  let result := tapeCheck n N rs b.1
  (result.1,result.2.1,b.2.2+result.2.2)



theorem guardDecisionEq (t : Table q) (c k n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let x := Wire.input (3*n) rs
    let r := integrated t c k n rs
    guardDecision t c k n rs =
      (r.1,r.2.1,r.2.2+(triangle (docs x)).length+1) := by
  let x := Wire.input (3*n) rs
  have h : (triangle (docs x)).length < x.length+1 := by
    rw [triangleLength,parseDocs]
    exact Nat.lt_succ_of_le (Wire.queryBounds n rs len).1
  dsimp only [guardDecision,integrated]
  rw [guardEq _ _ _ _ _ _ _ h]
  dsimp only
  rw [Nat.add_right_comm _ 1, Nat.add_right_comm _ (triangle (docs x)).length]

theorem fpGuard (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      let N := x.length
      let P := polyBound (c*3^k) (k+1) N
      let out := guardDecision t c k n rs
      out.2.2 ≤ (36*N+31)*N+12*P + k*(3*P+(12*N+6)*N)+N+1 ∧
      (out.1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpIntegrated (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  obtain ⟨bound,ok⟩ := h n hn L pos incL rs len inc dist sol


  dsimp only
  rw [guardDecisionEq _ _ _ _ _ len]
  refine ⟨?_,ok⟩
  dsimp only
  rw [triangleLength,parseDocs]
  exact Nat.add_le_add_right (Nat.add_le_add bound (Wire.queryBounds n rs len).1) 1

#print axioms rawIssue
#print axioms guardEq
#print axioms fpGuard
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def dropField : Nat → Tape → Tape
  | 0,a => a
  | f+1,a => if a.right.head?.join = some true then dropField f (move a none true)
              else move a none true

theorem dropSpec (m f : Nat) (xs : List Bool) (L : List Cell) (h : m < f) :
    ∃ R, dropField f (stored L (List.replicate m true ++ false::xs)) =
      stored (none::R) xs := by
  induction m generalizing f L with
  | zero => cases f with
    | zero => omega
    | succ f => exact ⟨L,rfl⟩
  | succ m ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [List.replicate_succ,List.cons_append,dropField]
      exact ih f (none::L) (by omega)

def row (i j : Nat) (L : List Cell) (xs : List Bool) :=
  stored (List.replicate i (some true) ++ none::L) (List.replicate j true ++ false::xs)

theorem returnRow (i j f : Nat) (L : List Cell) (xs : List Bool) (h : i < f) :
    back f (retreat (row i j L xs)) = row 0 (i+j) L xs := by
  induction i generalizing j f with
  | zero =>
    cases f with
    | zero => omega
    | succ f => cases j <;> simp [row,retreat,stored,move,back,List.replicate_succ]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [show retreat (row (i+1) j L xs) = row i (j+1) L xs by
            cases j <;> simp [row,retreat,stored,move,List.replicate_succ]]
      have e : (row i (j+1) L xs).right.head?.join = some true := by
        simp [row,stored,List.replicate_succ]
      have v := ih (j+1) f (by omega)
      unfold retreat at v
      rw [e,show i+(j+1)=i+1+j by omega] at v
      rw [back,e]
      exact v

def sweep (cap : Nat) : Nat → Tape → Tape → Tape × Tape
  | 0,a,d => (a,d)
  | f+1,a,d =>
    if a.right.head?.join = some true then sweep cap f (push a) (push d)
    else (back cap (retreat a),d)

theorem sweepSpec (i j k f cap : Nat) (L : List Cell) (xs : List Bool)
    (h : j < f) (g : i+j < cap) :
    sweep cap f (row i j L xs) (sink k) = (row 0 (i+j) L xs,sink (k+j)) := by
  induction j generalizing i k f with
  | zero =>
    cases f with
    | zero => omega
    | succ f =>
      rw [sweep,show (row i 0 L xs).right.head?.join = some false from rfl]
      simp [returnRow i 0 cap L xs (by omega)]
  | succ j ih =>
    cases f with
    | zero => omega
    | succ f =>
      have e : (row i (j+1) L xs).right.head?.join = some true := by
        simp [row,stored,List.replicate_succ]
      simp only [sweep,e,ite_true]
      rw [show push (row i (j+1) L xs) = row (i+1) j L xs by
          simp [row,stored,push,move,List.replicate_succ],
          show push (sink k) = sink (k+1) by simp [sink,push,move,List.replicate_succ],
          ih (i+1) (k+1) f (by omega) (by omega)]
      rw [show i+1+j=i+(j+1) by omega,show k+1+j=k+(j+1) by omega]

def rows (cap : Nat) : Nat → Tape → Tape → Tape
  | 0,_,d => d
  | f+1,a,d =>
    if a.right.head?.join = some true then
      let b := sweep cap cap a d
      rows cap f (move b.1 none true) b.2
    else d

theorem rowsSpec (l : List Unit) (k f cap : Nat) (L : List Cell) (xs : List Bool)
    (h : l.length < f) (g : l.length < cap) :
    rows cap f (row 0 l.length L xs) (sink k) = sink (k+(triangle l).length) := by
  induction l generalizing k f L with
  | nil =>
    cases f with
    | zero => omega
    | succ f => rfl
  | cons u l ih =>
    cases f with
    | zero => omega
    | succ f =>
      have e : (row 0 (l.length+1) L xs).right.head?.join = some true := by
        simp [row,stored,List.replicate_succ]
      simp only [List.length_cons,rows,e,ite_true]
      rw [sweepSpec 0 (l.length+1) k cap cap L xs (by simpa using g) (by simpa using g)]
      have step : move (row 0 (l.length+1) L xs) none true = row 0 l.length (none::L) xs := by
        simp [row,stored,move,List.replicate_succ]
      simp only [Nat.zero_add,step,ih _ f _ (by simpa using h) (by simp at g; omega),
        triangle,List.length_append,List.length_cons,Nat.add_assoc]

def build (cap : Nat) (a : Tape) :=
  let s := dropField cap (dropField cap a)
  back cap (retreat (rows cap cap s (sink 0)))

theorem buildSpec (p r : Nat) (l : List Unit) (xs : List Bool) (cap : Nat)
    (hp : p < cap) (hr : r < cap) (hl : l.length < cap)
    (ht : (triangle l).length < cap) :
    build cap (view [] (List.replicate p true ++ false ::
      (List.replicate r true ++ false :: (List.replicate l.length true ++ false::xs)))) =
      stored [none] (List.replicate (triangle l).length true) := by
  unfold build view
  obtain ⟨R,hR⟩ := dropSpec p cap (List.replicate r true ++ false ::
    (List.replicate l.length true ++ false::xs)) [none] hp
  obtain ⟨S,hS⟩ := dropSpec r cap (List.replicate l.length true ++ false::xs) (none::R) hr
  simp only [List.map_nil,List.nil_append]
  rw [hR,hS]
  change back cap (retreat (rows cap cap (row 0 l.length S xs) (sink 0))) = _
  rw [rowsSpec l 0 cap cap S xs hl hl,Nat.zero_add]
  have aux (j : Nat) (h : j < cap) :
      back cap (retreat (sink j)) = stored [none] (List.replicate j true) := by
    have general (i k f : Nat) (hi : i < f) :
        back f (retreat (onesTape i k)) = onesTape 0 (i+k) := by
      induction i generalizing k f with
      | zero =>
        cases f with
        | zero => omega
        | succ f => cases k <;> simp [onesTape,retreat,move,back,List.replicate_succ]
      | succ i ih =>
        cases f with
        | zero => omega
        | succ f =>
          rw [show retreat (onesTape (i+1) k) = onesTape i (k+1) by
                cases k <;> simp [onesTape,retreat,move,List.replicate_succ]]
          have e : (onesTape i (k+1)).right.head?.join = some true := by
            simp [onesTape,List.replicate_succ]
          have z := ih (k+1) f (by omega)
          unfold retreat at z
          rw [e,show i+(k+1)=i+1+k by omega] at z
          rw [back,e]
          exact z
    rw [show retreat (sink j) = retreat (onesTape j 0) from rfl,general j 0 cap h]
    simp [stored,onesTape]
  exact aux _ ht

theorem wireBuild (n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let x := Wire.input (3*n) rs
    build (x.length+1) (view [] x) =
      stored [none] (List.replicate (triangle (docs x)).length true) := by
  intro x
  have num := (Wire.queryBounds n rs len).1
  have size : x.length = 4*(3*n)+2*rs.length+10+3*n*(2*rs.length+2) := Wire.inSize _ _
  let l := docs x
  have e : l.length = 3*n := parseDocs _ _
  have ht : (triangle l).length < x.length+1 := by
    rw [triangleLength,e]
    exact Nat.lt_succ_of_le num
  let p := (Wire.pair (Wire.encodeNat (3*n)) (Wire.encodeNat rs.length)).length
  let r := (Wire.encodeNat (3*n)).length
  have hp : p < x.length+1 := by
    simp [p,Wire.pair,Wire.encodeNat]
    omega
  have hr : r < x.length+1 := by
    simp [r,Wire.encodeNat]
    omega
  have shape : ∃ tail, x = List.replicate p true ++ false ::
      (List.replicate r true ++ false :: (List.replicate l.length true ++ false::tail)) := by
    rw [e]
    simp only [x,p,r,Wire.input,Wire.pair,Wire.encodeNat,List.append_assoc,
      List.cons_append,List.nil_append]
    exact ⟨_,rfl⟩
  obtain ⟨tail,h⟩ := shape
  have u := buildSpec p r l tail (x.length+1) hp hr (by omega) ht
  rw [← h] at u
  exact u


theorem builtLoop (t : Table q) (c k n : Nat) (rs : List Vertex) (len : rs.length=2*n)
    (i : Tape) (s : Config q) (a : Tape) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let l := triangle (docs x)
    guarded t c k N (view [] x) (N+1) (build (N+1) (view [] x)) i s a =
      guarded t c k N (view [] x) (N+1) (stored [] (List.replicate l.length true)) i s a := by
  intro x N l
  have h : l.length < N+1 := by
    unfold l
    rw [triangleLength,parseDocs]
    exact Nat.lt_succ_of_le (Wire.queryBounds n rs len).1
  have b : build (N+1) (view [] x) = stored [none] (List.replicate l.length true) :=
    wireBuild n rs len
  rw [b,guardEq _ _ _ _ _ _ _ h,guardEq _ _ _ _ _ _ _ h]

#print axioms wireBuild
#print axioms builtLoop
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

-- Count one tick per tested return cell, including the terminating blank.
def backTicks : Nat → Tape → Nat
  | 0,_ => 0
  | f+1,a => if a.right.head?.join = none then 1
             else backTicks f (move a (some true) false)+1

theorem returnTicks (i j f : Nat) (L : List Cell) (xs : List Bool) (h : i < f) :
    backTicks f (retreat (row i j L xs)) = i+1 := by
  induction i generalizing j f with
  | zero =>
    cases f with
    | zero => omega
    | succ f => cases j <;> simp [row,retreat,stored,move,backTicks,List.replicate_succ]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [show retreat (row (i+1) j L xs) = row i (j+1) L xs by
            cases j <;> simp [row,retreat,stored,move,List.replicate_succ]]
      have e : (row i (j+1) L xs).right.head?.join = some true := by
        simp [row,stored,List.replicate_succ]
      have v := ih (j+1) f (by omega)
      unfold retreat at v
      rw [e] at v
      simp [backTicks,e,v]


-- Forward scans charge both the source move and the output write.
def sweepTicks (cap : Nat) : Nat → Tape → Nat
  | 0,_ => 0
  | f+1,a =>
    if a.right.head?.join = some true then sweepTicks cap f (push a)+2
    else backTicks cap (retreat a)+1

theorem sweepTime (i j f cap : Nat) (L : List Cell) (xs : List Bool)
    (h : j < f) (g : i+j < cap) :
    sweepTicks cap f (row i j L xs) = i+3*j+2 := by
  induction j generalizing i f with
  | zero =>
    cases f with
    | zero => omega
    | succ f =>
      rw [sweepTicks,show (row i 0 L xs).right.head?.join = some false from rfl]
      simp [returnTicks i 0 cap L xs (by omega)]
  | succ j ih =>
    cases f with
    | zero => omega
    | succ f =>
      have e : (row i (j+1) L xs).right.head?.join = some true := by
        simp [row,stored,List.replicate_succ]
      simp only [sweepTicks,e,ite_true]
      rw [show push (row i (j+1) L xs) = row (i+1) j L xs by
            simp [row,stored,push,move,List.replicate_succ],
          ih (i+1) f (by omega) (by omega)]
      omega

def rowTicks (cap : Nat) : Nat → Tape → Tape → Nat
  | 0,_,_ => 0
  | f+1,a,d =>
    if a.right.head?.join = some true then
      let b := sweep cap cap a d
      sweepTicks cap cap a + 2 + rowTicks cap f (move b.1 none true) b.2
    else 1

theorem rowsTime (l : List Unit) (k f cap : Nat) (L : List Cell) (xs : List Bool)
    (h : l.length < f) (g : l.length < cap) :
    rowTicks cap f (row 0 l.length L xs) (sink k) = 3*(triangle l).length+4*l.length+1 := by
  induction l generalizing k f L with
  | nil =>
    cases f with
    | zero => omega
    | succ f => rfl
  | cons u l ih =>
    cases f with
    | zero => omega
    | succ f =>
      have e : (row 0 (l.length+1) L xs).right.head?.join = some true := by
        simp [row,stored,List.replicate_succ]
      simp only [List.length_cons,rowTicks,e,ite_true]
      rw [sweepTime 0 (l.length+1) cap cap L xs (by simpa using g) (by simpa using g),sweepSpec 0 (l.length+1) k cap cap L xs (by simpa using g) (by simpa using g)]
      have step : move (row 0 (l.length+1) L xs) none true = row 0 l.length (none::L) xs := by
        simp [row,stored,move,List.replicate_succ]
      simp only [Nat.zero_add,step,ih _ f _ (by simpa using h) (by simp at g; omega),
        triangle,List.length_append,List.length_cons,Nat.add_assoc]
      omega


-- Reserve cap for each field skip and the final rewind, plus one retreat.
def buildBudget (cap : Nat) (a : Tape) :=
  3*cap+1+rowTicks cap cap (dropField cap (dropField cap a)) (sink 0)

theorem budgetShape (p r : Nat) (l : List Unit) (xs : List Bool) (cap : Nat)
    (hp : p < cap) (hr : r < cap) (hl : l.length < cap)
 :
    buildBudget cap (view [] (List.replicate p true ++ false ::
      (List.replicate r true ++ false :: (List.replicate l.length true ++ false::xs)))) =
      3*cap+1+(3*(triangle l).length+4*l.length+1) := by
  unfold buildBudget view
  obtain ⟨R,hR⟩ := dropSpec p cap (List.replicate r true ++ false ::
    (List.replicate l.length true ++ false::xs)) [none] hp
  obtain ⟨S,hS⟩ := dropSpec r cap (List.replicate l.length true ++ false::xs) (none::R) hr
  simp only [List.map_nil,List.nil_append]
  rw [hR,hS]
  change 3*cap+1+rowTicks cap cap (row 0 l.length S xs) (sink 0) = _
  rw [rowsTime l 0 cap cap S xs hl hl]

theorem wireBudget (n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let x := Wire.input (3*n) rs
    buildBudget (x.length+1) (view [] x) ≤ 10*x.length+5 := by
  intro x
  have num := (Wire.queryBounds n rs len).1
  have size : x.length = 4*(3*n)+2*rs.length+10+3*n*(2*rs.length+2) := Wire.inSize _ _
  let l := docs x
  have e : l.length = 3*n := parseDocs _ _
  have ht : (triangle l).length < x.length+1 := by
    rw [triangleLength,e]
    exact Nat.lt_succ_of_le num
  let p := (Wire.pair (Wire.encodeNat (3*n)) (Wire.encodeNat rs.length)).length
  let r := (Wire.encodeNat (3*n)).length
  have hp : p < x.length+1 := by
    simp [p,Wire.pair,Wire.encodeNat]
    omega
  have hr : r < x.length+1 := by
    simp [r,Wire.encodeNat]
    omega
  have shape : ∃ tail, x = List.replicate p true ++ false ::
      (List.replicate r true ++ false :: (List.replicate l.length true ++ false::tail)) := by
    rw [e]
    simp only [x,p,r,Wire.input,Wire.pair,Wire.encodeNat,List.append_assoc,
      List.cons_append,List.nil_append]
    exact ⟨_,rfl⟩
  obtain ⟨tail,h⟩ := shape
  have u := budgetShape p r l tail (x.length+1) hp hr (by omega)
  rw [← h] at u
  rw [u]
  omega


def constructed (t : Table q) (c k n : Nat) (rs : List Vertex) :=
  let x := Wire.input (3*n) rs
  let N := x.length
  let a := blank (3*N+2*polyBound c k (3*N)+2) [] []
  let l := triangle (docs x)
  let b := guarded t c k N (view [] x) (N+1) (build (N+1) (view [] x)) (digits 0 []) (prime q a) ⟨[],List.replicate (l.length+1) none⟩
  let result := tapeCheck n N rs b.1
  (result.1,result.2.1,b.2.2+result.2.2+buildBudget (N+1) (view [] x))




theorem constructedEq (t : Table q) (c k n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let x := Wire.input (3*n) rs
    let b := guardDecision t c k n rs
    constructed t c k n rs = (b.1,b.2.1,b.2.2+buildBudget (x.length+1) (view [] x)) := by
  dsimp only [constructed,guardDecision]
  rw [builtLoop t c k n rs len]

theorem fpConstructed (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      let N := x.length
      let P := polyBound (c*3^k) (k+1) N
      let out := constructed t c k n rs
      out.2.2 ≤ (36*N+31)*N+12*P + k*(3*P+(12*N+6)*N)+N+1+(10*N+5) ∧
      (out.1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpGuard (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  obtain ⟨bound,ok⟩ := h n hn L pos incL rs len inc dist sol



  dsimp only
  rw [constructedEq t c k n rs len]
  exact ⟨Nat.add_le_add bound (wireBudget n rs len),ok⟩

#print axioms rowsTime
#print axioms wireBudget
#print axioms fpConstructed
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def duplicate (n : Nat) (a : Tape) :=
  let d := forward false (n+1) a (endAt [])
  (reset n d.1,reset n d.2)

theorem duplicateSpec (x : List Bool) :
    duplicate x.length (view [] x) = (view [] x,view [] x) := by
  unfold duplicate
  rw [pass]
  simp only [List.append_nil,resetSrc,Bool.false_or]
  rw [show x.map (fun b => b) = x from List.map_id x]
  rw [← List.length_reverse (as := x),resetEnd]
  simp

-- Once the final bit has been written, the first left move recreates the
-- terminating blank whether it was explicit or implicit.
theorem sparse (t : Table q) (c k n : Nat) (src : Tape) (u : Unit) (l : List Unit)
    (i : Tape) (s : Config q) (L : List Cell) (r : List Cell) (hr : r.tail = []) :
    drive t c k n src (u::l) i s ⟨L,r⟩ =
      drive t c k n src (u::l) i s ⟨L,List.replicate (l.length+2) none⟩ := by
  induction l generalizing i s L u r with
  | nil =>
    simp only [drive,move,hr]
    rfl
  | cons v l ih =>
    have step (b : Bool) :
        move ⟨L,r⟩ (some b) true = (⟨some b::L,[]⟩ : Tape) := by simp [move,hr]
    have full (b : Bool) :
        move ⟨L,List.replicate ((v::l).length+2) none⟩ (some b) true =
          (⟨some b::L,List.replicate (l.length+2) none⟩ : Tape) := by
      rw [List.length_cons,show l.length+1+2=l.length+2+1 by omega,List.replicate_succ]
      rfl
    conv => lhs; rw [drive]
    conv => rhs; rw [drive]
    simp only [step,full,ih v _ _ _ [] rfl]

theorem sparseLoop (t : Table q) (c k n : Nat) (rs : List Vertex) (len : rs.length=2*n)
    (i : Tape) (s : Config q) :
    let x := Wire.input (3*n) rs
    let N := x.length
    let l := triangle (docs x)
    let g := build (N+1) (view [] x)
    guarded t c k N (view [] x) (N+1) g i s ⟨[],[none]⟩ =
      guarded t c k N (view [] x) (N+1) g i s ⟨[],List.replicate (l.length+1) none⟩ := by
  intro x N l g
  have h : l.length < N+1 := by
    unfold l
    rw [triangleLength,parseDocs]
    exact Nat.lt_succ_of_le (Wire.queryBounds n rs len).1
  have b : g = stored [none] (List.replicate l.length true) := wireBuild n rs len
  rw [b,guardEq _ _ _ _ _ _ _ h,guardEq _ _ _ _ _ _ _ h]
  have a : drive t c k N (view [] x) l i s ⟨[],[none]⟩ =
      drive t c k N (view [] x) l i s ⟨[],List.replicate (l.length+1) none⟩ := by
    cases l with
    | nil => rfl
    | cons u ys => exact sparse _ _ _ _ _ u ys _ _ _ _ rfl
  rw [a]

-- N forward reads and writes, a blank test, two retreats and two rewinds.
def scratch (t : Table q) (c k n : Nat) (rs : List Vertex) :=
  let x := Wire.input (3*n) rs
  let N := x.length
  let a := blank (3*N+2*polyBound c k (3*N)+2) [] []
  let d := duplicate N (view [] x)
  let b := guarded t c k N d.1 (N+1) (build (N+1) d.2) (digits 0 []) (prime q a) ⟨[],[none]⟩
  let result := tapeCheck n N rs b.1
  (result.1,result.2.1,b.2.2+result.2.2+buildBudget (N+1) d.2+(4*N+5))

theorem scratchEq (t : Table q) (c k n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let x := Wire.input (3*n) rs
    let b := constructed t c k n rs
    scratch t c k n rs = (b.1,b.2.1,b.2.2+(4*x.length+5)) := by
  dsimp only [scratch,constructed]
  rw [duplicateSpec]
  dsimp only
  rw [sparseLoop t c k n rs len]

theorem fpScratch (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      let N := x.length
      let P := polyBound (c*3^k) (k+1) N
      let out := scratch t c k n rs
      out.2.2 ≤ (36*N+31)*N+12*P + k*(3*P+(12*N+6)*N)+N+1+(10*N+5)+(4*N+5) ∧
      (out.1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpConstructed (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  obtain ⟨bound,ok⟩ := h n hn L pos incL rs len inc dist sol



  dsimp only

  rw [scratchEq t c k n rs len]
  exact ⟨Nat.add_le_add_right bound _,ok⟩

#print axioms duplicateSpec
#print axioms sparseLoop
#print axioms fpScratch
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def stroke (n : Nat) (a d : Tape) :=
  let b := forward false (n+1) a d
  (reset n b.1,b.2)

theorem strokeSpec (x y : List Bool) :
    stroke x.length (view [] x) (endAt y) = (view [] x,endAt (x.reverse ++ y)) := by
  unfold stroke
  rw [pass]
  simp only [List.append_nil,resetSrc,Bool.false_or]
  rw [show x.map (fun b => b) = x from List.map_id x]

def triple (n : Nat) (a : Tape) :=
  let b := stroke n a (endAt [])
  let d := stroke n b.1 b.2
  let e := stroke n d.1 d.2
  (e.1,reset (3*n) e.2)

theorem tripleSpec (x : List Bool) :
    triple x.length (view [] x) = (view [] x,view [] (x ++ x ++ x)) := by
  simp only [triple,strokeSpec,List.append_nil]
  rw [show 3*x.length = (x.reverse ++ (x.reverse ++ x.reverse)).length by
        simp; omega,resetEnd]
  simp

-- The first move into implicit blank space exposes two blank cells.
theorem extendBlank (n : Nat) :
    move (blank (n+2) [] []) none false = blank (n+1+2) [] [] := by
  simp [blank,frame,move,List.replicate_succ]

def reserve (double : Bool) : Nat → Tape → Tape → Tape
  | 0,_,a => a
  | f+1,z,a =>
    match z.right.head?.join with
    | none => a
    | some b =>
      let next := move a none false
      reserve double f (move z (some b) true) (if double then move next none false else next)

theorem reserveSpec (d : Bool) (xs : List Bool) (L : List Cell) (n : Nat) :
    reserve d (xs.length+1) (stored L xs) (blank (n+2) [] []) =
      blank (n+(if d then 2 else 1)*xs.length+2) [] [] := by
  induction xs generalizing L n with
  | nil => simp [reserve,stored]
  | cons b xs ih =>
    rw [List.length_cons,reserve]
    change reserve d (xs.length+1) (stored (some b::L) xs)
      (if d then move (move (blank (n+2) [] []) none false) none false
       else move (blank (n+2) [] []) none false) = _
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,extendBlank,ih] <;>
      congr 1 <;> omega

def prepare (c k n : Nat) (a : Tape) :=
  let d := triple n a
  let p := polyBound c k (3*n)
  let m := (runPasses (k*(3*p+4*(3*n)+6))
    (k,⟨.done,onesTape 0 0,onesTape 0 c,d.2⟩)).2
  let b := reserve false (3*n+1) m.query (move ⟨[],[]⟩ none false)
  (d.1,reserve true (p+1) m.dst b)

theorem prepareSpec (c k : Nat) (x : List Bool) :
    prepare c k x.length (view [] x) =
      (view [] x,blank (3*x.length+2*polyBound c k (3*x.length)+2) [] []) := by
  let z := x ++ x ++ x
  have e : 3*x.length = z.length := by simp [z]; omega
  obtain ⟨_,_,u,v⟩ := fixedSchedule c k z
  unfold budget boundary at u v
  unfold prepare
  rw [tripleSpec,e]
  dsimp only
  rw [u,v,fuelWord]
  change (_,reserve true _ _ (reserve false (z.length+1) (stored [none] z)
    (blank (0+2) [] []))) = _
  rw [reserveSpec]
  have r := reserveSpec true (List.replicate (polyBound c k z.length) true) [none] z.length
  rw [List.length_replicate] at r
  simpa using congrArg (fun a => (view [] x,a)) r

-- Three forward copies and rewinds, destination rewind, fuel schedule,
-- initial blank move, and one scan each of the query and fuel tapes.
def spaceBudget (c k n : Nat) :=
  let p := polyBound c k (3*n)
  3*(3*n+3)+(3*n+2)+k*(3*p+4*(3*n)+6)+1+(2*(3*n)+1)+(3*p+1)

theorem spaceCost (c k n : Nat) :
    let p := polyBound c k (3*n)
    spaceBudget c k n = 18*n+14+3*p+k*(3*p+12*n+6) := by
  simp only [spaceBudget,show 4*(3*n)=12*n by omega]
  omega

def provisioned (t : Table q) (c k n : Nat) (rs : List Vertex) :=
  let x := Wire.input (3*n) rs
  let N := x.length
  let w := prepare c k N (view [] x)
  let d := duplicate N w.1
  let b := guarded t c k N d.1 (N+1) (build (N+1) d.2) (digits 0 []) (prime q w.2) ⟨[],[none]⟩
  let result := tapeCheck n N rs b.1
  (result.1,result.2.1,b.2.2+result.2.2+buildBudget (N+1) d.2+(4*N+5)+spaceBudget c k N)


theorem provisionedEq (t : Table q) (c k n : Nat) (rs : List Vertex) :
    let x := Wire.input (3*n) rs
    let b := scratch t c k n rs
    provisioned t c k n rs = (b.1,b.2.1,b.2.2+spaceBudget c k x.length) := by
  dsimp only [provisioned,scratch]
  rw [prepareSpec]

theorem fpProvisioned (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      let N := x.length
      let P := polyBound (c*3^k) (k+1) N
      let out := provisioned t c k n rs
      out.2.2 ≤ (36*N+31)*N+12*P + k*(3*P+(12*N+6)*N)+N+1+(10*N+5)+(4*N+5)+spaceBudget c k N ∧
      (out.1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpScratch (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  obtain ⟨bound,ok⟩ := h n hn L pos incL rs len inc dist sol



  dsimp only


  rw [provisionedEq]
  exact ⟨Nat.add_le_add_right bound _,ok⟩

#print axioms prepareSpec
#print axioms spaceCost
#print axioms fpProvisioned
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

inductive Header where
  | outer | inner | first | second | third | rest

def advance : Header → Bool → Header
  | .outer,b => if b then .outer else .inner
  | .inner,b => if b then .inner else .first
  | .first,b => if b then .second else .rest
  | .second,b => if b then .third else .rest
  | .third,b => if b then .first else .rest
  | .rest,_ => .rest

def emitThird : Header → Bool → Nat
  | .third,true => 1
  | _,_ => 0

def headerCount : List Bool → Header → Nat
  | [],_ => 0
  | b::xs,h => emitThird h b + headerCount xs (advance h b)

theorem prefixes (p r : Nat) (xs : List Bool) :
    headerCount (List.replicate p true ++ false::(List.replicate r true ++ false::xs)) .outer =
      headerCount xs .first := by
  induction p with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,headerCount,emitThird,advance,Nat.zero_add]
    change headerCount (List.replicate r true ++ false::xs) .inner = _
    induction r with
    | zero => simp [headerCount,advance,emitThird]
    | succ r ih => simp [List.replicate_succ,headerCount,emitThird,advance,ih]
  | succ p ih => simp [List.replicate_succ,headerCount,emitThird,advance,ih]

theorem triples (n : Nat) (xs : List Bool) :
    headerCount (List.replicate (3*n) true ++ false::xs) .first = n := by
  induction n with
  | zero =>
    have h : headerCount xs .rest = 0 := by
      induction xs with
      | nil => rfl
      | cons b xs ih => simp [headerCount,advance,emitThird,ih]
    simp [headerCount,advance,emitThird,h]
  | succ n ih =>
    rw [Nat.mul_succ]
    simp [List.replicate_succ,headerCount,advance,emitThird,ih]
    omega

theorem headerSpec (n : Nat) (rs : List Vertex) :
    headerCount (Wire.input (3*n) rs) .outer = n := by
  simp only [Wire.input,Wire.pair,Wire.encodeNat,List.append_assoc,List.cons_append,
    List.nil_append,prefixes,triples]

-- Read until the first blank. The second tape preserves the scanned word.
def inspectWord : List Cell → Header → Tape → Nat × Nat × Tape
  | [],_,a | none::_,_,a => (0,0,a)
  | some b::xs,h,a =>
    let r := inspectWord xs (advance h b) (move a (some b) true)
    (r.1+1,emitThird h b + r.2.1,r.2.2)

theorem inspectSpec (x ys : List Bool) (h : Header) :
    inspectWord (x.map some) h (endAt ys) =
      (x.length,headerCount x h,endAt (x.reverse ++ ys)) := by
  induction x generalizing ys h with
  | nil => rfl
  | cons b x ih =>
    rw [List.map_cons,inspectWord,show move (endAt ys) (some b) true = endAt (b::ys) from rfl,ih]
    simp [headerCount]

def readInput (a : Tape) :=
  let r := inspectWord a.right .outer (endAt [])
  (r.1,r.2.1,reset r.1 r.2.2)

theorem readInputSpec (n : Nat) (rs : List Vertex) :
    let x := Wire.input (3*n) rs
    readInput (initTape x) = (x.length,n,view [] x) := by
  intro x
  have h : reset x.length (endAt x.reverse) = view [] x := by
    rw [← List.length_reverse (as := x),resetEnd,List.reverse_reverse]
  simp only [readInput,initTape,inspectSpec,List.append_nil,h]
  rw [headerSpec]

def measured (t : Table q) (c k : Nat) (a : Tape) (rs : List Vertex) :=
  let r := readInput a
  let N := r.1
  let w := prepare c k N r.2.2
  let d := duplicate N w.1
  let b := guarded t c k N d.1 (N+1) (build (N+1) d.2) (digits 0 []) (prime q w.2) ⟨[],[none]⟩
  let result := tapeCheck r.2.1 N rs b.1
  (result.1,result.2.1,b.2.2+result.2.2+buildBudget (N+1) d.2+(4*N+5)+spaceBudget c k N+(3*N+3))

theorem measuredEq (t : Table q) (c k n : Nat) (rs : List Vertex) :
    let x := Wire.input (3*n) rs
    let b := provisioned t c k n rs
    measured t c k (initTape x) rs = (b.1,b.2.1,b.2.2+(3*x.length+3)) := by
  dsimp only [measured,provisioned]
  rw [readInputSpec]

theorem fpMeasured (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      let N := x.length
      let P := polyBound (c*3^k) (k+1) N
      let out := measured t c k (initTape x) rs
      out.2.2 ≤ (36*N+31)*N+12*P + k*(3*P+(12*N+6)*N)+N+1+(10*N+5)+(4*N+5)+spaceBudget c k N+(3*N+3) ∧
      (out.1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpProvisioned (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  obtain ⟨bound,ok⟩ := h n hn L pos incL rs len inc dist sol



  dsimp only



  rw [measuredEq]
  exact ⟨Nat.add_le_add_right bound _,ok⟩

#print axioms readInputSpec
#print axioms fpMeasured
end Slots.Graph.Machine.Fuel.Index

namespace Slots.Graph.Machine.Fuel.Index
open Boundless.Problems.Reserve.MachineModel

def unpack (w : Nat) : Nat → List Bool → List (List Bool)
  | 0,_ => []
  | m+1,bs =>
    let tail := skip bs.tail
    tail.take w :: unpack w m (tail.drop w)

theorem unpackSpec (w : Nat) (a : List (List Bool)) (h : ∀ r ∈ a, r.length=w) :
    unpack w a.length (Wire.encodeList a) = a := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    have e := h r (by simp)
    simp only [List.length_cons,Wire.encodeList,Wire.pair,unpack,List.tail_cons,
      List.append_assoc,List.cons_append,List.nil_append,skipPrefix]
    rw [← e,List.take_left,List.drop_left,e,ih (fun x hx => h x (by simp [hx]))]

def incidence (m : Nat) (rs : List Vertex) :=
  (List.finRange m).map fun d => (List.finRange rs.length).map (rel rs d)

theorem readMatrix (m : Nat) (rs : List Vertex) :
    unpack rs.length m (skip (skip (skip (skip (Wire.input m rs))))) = incidence m rs := by
  have u := unpackSpec rs.length (incidence m rs) (by
    intro r hr
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hr
    simp)
  rw [show (incidence m rs).length = m by simp [incidence]] at u
  simp only [Wire.input,Wire.pair,Wire.encodeNat,List.append_assoc,List.cons_append,List.nil_append,skipPrefix]
  exact u

def column (a : List (List Bool)) (j : Nat) :=
  (List.range a.length).filter fun i => ((a[i]?.getD [])[j]?).getD false

theorem columnSpec (m : Nat) (rs : List Vertex) (j : Fin rs.length)
    (inc : (rs.flatMap edges).Perm (List.range m ++ List.range m))
    (dist : ∀ r ∈ rs, (edges r).Nodup) :
    column (incidence m rs) j.val = edges (arrange (rs.get j)) := by
  have hr := List.get_mem rs j
  have hd := dist _ hr
  have mem (i : Nat) :
      i ∈ column (incidence m rs) j.val ↔ i ∈ edges (rs.get j) := by
    unfold column
    rw [List.mem_filter]
    have len : (incidence m rs).length = m := by simp [incidence]
    rw [len,List.mem_range]
    by_cases hi : i < m
    · have e : i < (incidence m rs).length := by omega
      rw [List.getElem?_eq_getElem e]
      simp [incidence,rel,hi,List.get_eq_getElem,j.isLt]
    · have no : i ∉ edges (rs.get j) := by
        intro h
        have z := inc.mem_iff.mp (List.mem_flatMap.mpr ⟨_,hr,h⟩)
        simp [hi] at z
      exact iff_of_false (fun h => hi h.1) no
  have nd : (column (incidence m rs) j.val).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  have p := (List.perm_ext_iff_of_nodup nd hd).mpr mem
  have s := strict _ hd
  have left : (column (incidence m rs) j.val).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have right : (edges (arrange (rs.get j))).Pairwise (· < ·) := by
    simp [List.get_eq_getElem] at s; simp [edges]; omega
  exact (p.trans (rearranged _).symm).eq_of_pairwise (by intro a b _ _ x y; omega) left right

def vertexOf : List Nat → Vertex
  | [a,b,c] => ⟨a,b,c⟩
  | _ => ⟨0,0,0⟩

def recoverRows (n : Nat) (x : List Bool) :=
  let a := unpack (2*n) (3*n) (skip (skip (skip (skip x))))
  (List.finRange (2*n)).map fun j => vertexOf (column a j.val)

theorem recoverSpec (n : Nat) (rs : List Vertex) (len : rs.length=2*n)
    (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (dist : ∀ r ∈ rs, (edges r).Nodup) :
    recoverRows n (Wire.input (3*n) rs) = rs.map arrange := by
  unfold recoverRows
  rw [← len,readMatrix]
  conv => rhs; rw [← readRows rs,List.map_map]
  apply List.map_congr_left
  intro j _
  rw [columnSpec _ _ j inc dist]
  rfl

theorem mapRows {α : Type} (rs : List Vertex) (g : Vertex → α) :
    (List.finRange rs.length).map (fun j => g (rs.get j)) = rs.map g := by
  conv => rhs; rw [← readRows rs,List.map_map]
  rfl

theorem incidenceArr (m : Nat) (rs : List Vertex) :
    incidence m (rs.map arrange) = incidence m rs := by
  unfold incidence
  apply List.map_congr_left
  intro d _
  have e (ys : List Vertex) :
      (List.finRange ys.length).map (rel ys d) =
        ys.map (fun r => decide (d.val ∈ edges r)) := mapRows ys (fun r => decide (d.val ∈ edges r))
  rw [e,e,List.map_map]
  apply List.map_congr_left
  intro r _
  simp [(rearranged r).mem_iff]

theorem inputArr (m : Nat) (rs : List Vertex) :
    Wire.input m (rs.map arrange) = Wire.input m rs := by
  change Wire.pair _ (Wire.encodeList (incidence m (rs.map arrange))) =
    Wire.pair _ (Wire.encodeList (incidence m rs))
  rw [incidenceArr,List.length_map]

theorem hitsArr {m : Nat} (π : Fin m → Fin m) (r : Vertex) (j : Fin m) :
    hits π (arrange r) j = hits π r j := by
  simp [hits,(rearranged r).mem_iff]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem scoreArr {m : Nat} (w : Nat → K) (rs : List Vertex) (π : Fin m → Fin m) :
    matrixScore w (rs.map arrange) π = matrixScore w rs π := by
  unfold matrixScore
  congr 1
  apply List.map_congr_left
  intro j _
  let g (r : Vertex) := if (π j).val ∈ edges r then ((1:K)/2)^hits π r j else 0
  have e (ys : List Vertex) :
      ((List.finRange ys.length).map fun t => if rel ys (π j) t then
        ((1:K)/2)^hits π (ys.get t) j else 0) = ys.map g := by
    simpa [rel,g] using mapRows ys g
  rw [e,e,List.map_map]
  have eq : g ∘ arrange = g := by
    funext r
    simp [g,hitsArr,(rearranged r).mem_iff]
  rw [eq]

theorem flatArr (rs : List Vertex) :
    ((rs.map arrange).flatMap edges).Perm (rs.flatMap edges) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    exact (rearranged r).append ih

theorem colourArr (rs : List Vertex) (colour : Nat → Nat) :
    (∀ r ∈ rs.map arrange, ((edges r).map colour).Perm [0,1,2]) ↔
    (∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  constructor
  · intro h r hr
    exact ((rearranged r).map colour).symm.trans (h _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · intro h r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact ((rearranged v).map colour).trans (h _ hv)

-- The returned cost component covers the measured driver, excluding decoding.
def decoded {q : Nat} (t : Table q) (c k : Nat) (x : List Bool) :=
  measured t c k (initTape x) (recoverRows (headerCount x .outer) x)

theorem fpDecoded (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      let N := x.length
      let P := polyBound (c*3^k) (k+1) N
      let out := decoded t c k x
      out.2.2 ≤ (36*N+31)*N+12*P + k*(3*P+(12*N+6)*N)+N+1+(10*N+5)+(4*N+5)+spaceBudget c k N+(3*N+3) ∧
      (out.1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpMeasured (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  have hd : ∀ r ∈ rs.map arrange, (edges r).Nodup := by
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact (rearranged v).nodup_iff.mpr (dist v hv)
  obtain ⟨π,b,eq,opt⟩ := sol
  have v := h n hn L pos incL (rs.map arrange) (by simpa using len)
    ((flatArr rs).trans inc) hd ⟨π,b,by rw [inputArr]; exact eq,by
      intro σ bijσ
      rw [scoreArr,scoreArr]
      exact opt σ bijσ⟩
  dsimp only at v ⊢
  rw [inputArr] at v
  unfold decoded
  rw [headerSpec,recoverSpec n rs len inc dist]
  exact ⟨v.1,v.2.trans (exists_congr (colourArr rs))⟩

#print axioms recoverSpec
#print axioms scoreArr
#print axioms fpDecoded
end Slots.Graph.Machine.Fuel.Index
