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

namespace Slots.Graph
open Level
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

namespace Slots.Graph
theorem approximateMatrixTest (n : Nat) (hn : 0 < n) (log : Nat → K)
    (grow : ∀ i j, 0 < i → i < j → log i < log j)
    (prod : ∀ i j, 0 < i → 0 < j → log (i*j) = log i + log j)
    (rs : List Vertex) (len : rs.length=2*n)
    (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (π : Fin (3*n) → Fin (3*n)) (b : bij π)
    (near : let w := fun j => log 2 / log (j+2)
            ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
              4 * matrixScore w rs σ < 4 * matrixScore w rs π + (w (2*n-1) - w (2*n))) :
    (∀ d : Fin (3*n), ((List.finRange rs.length).filter (rel rs d)).length = 2) ∧
    ((∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
      ∀ r ∈ rs, ((edges r).map (fun i => paint n ((ids π).idxOf i))).Perm [0,1,2]) := by
  refine ⟨support rs inc distinct,?_,fun ok => ⟨_,ok⟩⟩
  intro yes
  let w := fun j => log 2 / log (j+2)
  have one := prod 1 1 (by decide) (by decide)
  simp only [Nat.one_mul] at one
  have positive (i : Nat) : 0 < log (i+2) := by
    have := grow 1 (i+2) (by decide) (by omega)
    grind
  have dec (i j : Nat) (lt : i < j) : w j < w i :=
    quotientDec (log 2) (log (i+2)) (log (j+2)) (positive 0) (positive i)
      (grow _ _ (by omega) (by omega))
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
  obtain ⟨order,po,hit⟩ :=
    (equivalence n w u v h sep rs _ len List.nodup_range inc distinct).2.mpr yes
  obtain ⟨σ,bs,rfl⟩ := decodeOrder order po
  have bridge (τ : Fin (3*n) → Fin (3*n)) (bt : bij τ) :
      score n w rs (ids τ) = 4 * matrixScore w rs τ := by
    rw [sameScore n w rs len inc distinct τ bt]
    exact scoreIdentity n w _ (allRanks n rs _ _ len List.nodup_range inc distinct (encodeOrder τ bt))
  rw [bridge σ bs] at hit
  have g := allRanks n rs _ _ len List.nodup_range inc distinct (encodeOrder π b)
  have ok : ∀ r ∈ rs.map (ranked (ids π)), proper n r := by
    apply Classical.byContradiction
    intro bad
    have gap : score n w rs (ids π) + (w (2*n-1) - w (2*n)) ≤ ceiling n w :=
      logGap n hn log grow prod _ g bad
    rw [bridge π b,← hit] at gap
    have close : 4 * matrixScore w rs σ < 4 * matrixScore w rs π + (w (2*n-1) - w (2*n)) :=
      near σ bs
    grind
  intro r hr
  exact extract n (ids π) r (ok _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
#print axioms approximateMatrixTest
end Slots.Graph

namespace Slots.Graph
theorem roundedMatrixTest (n : Nat) (hn : 0 < n) (log : Nat → K)
    (grow : ∀ i j, 0 < i → i < j → log i < log j)
    (prod : ∀ i j, 0 < i → 0 < j → log (i*j) = log i + log j)
    (rs : List Vertex) (len : rs.length=2*n)
    (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (π : Fin (3*n) → Fin (3*n)) (b : bij π)
    (est : (Fin (3*n) → Fin (3*n)) → K) (ε : K)
    (precision : let w := fun j => log 2 / log (j+2)
                 8 * ε < w (2*n-1) - w (2*n))
    (accurate : let w := fun j => log 2 / log (j+2)
                ∀ τ, bij τ → est τ - ε ≤ matrixScore w rs τ ∧ matrixScore w rs τ ≤ est τ + ε)
    (best : ∀ τ, bij τ → est τ ≤ est π) :
    (∀ d : Fin (3*n), ((List.finRange rs.length).filter (rel rs d)).length = 2) ∧
    ((∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
      ∀ r ∈ rs, ((edges r).map (fun i => paint n ((ids π).idxOf i))).Perm [0,1,2]) := by
  apply approximateMatrixTest n hn log grow prod rs len inc distinct π b
  intro w σ bs
  have left := (accurate π b).1
  have right := (accurate σ bs).2
  have opt := best σ bs
  dsimp at precision
  unfold w
  grind
#print axioms roundedMatrixTest
end Slots.Graph

namespace Slots.Graph
theorem zoneOfMargin (u v d x : K) (p : 0 < d) (i : Level) (m : Margin u v d x i) :
    Zone u v ⟨x,i,Level.first⟩ := by
  cases i <;> simp only [Zone,Margin] at m ⊢ <;> grind

theorem perturbedMatrixTest (n : Nat) (hn : 0 < n) (log : Nat → K)
    (grow : ∀ i j, 0 < i → i < j → log i < log j)
    (prod : ∀ i j, 0 < i → 0 < j → log (i*j) = log i + log j)
    (rs : List Vertex) (len : rs.length=2*n)
    (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (π : Fin (3*n) → Fin (3*n)) (b : bij π)
    (est : Nat → K) (ε : K) (nonneg : 0 ≤ ε)
    (accurate : ∀ j, j < 3*n →
      log 2 / log (j+2) - ε ≤ est j ∧ est j ≤ log 2 / log (j+2) + ε)
    (precision : let w := fun j => log 2 / log (j+2)
                 ε+ε < w (2*n-1) - w (2*n))
    (near : let w := fun j => log 2 / log (j+2)
            ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
              4 * matrixScore est rs σ < 4 * matrixScore est rs π +
                (w (2*n-1) - w (2*n) - (ε+ε))) :
    (∀ d : Fin (3*n), ((List.finRange rs.length).filter (rel rs d)).length = 2) ∧
    ((∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
      ∀ r ∈ rs, ((edges r).map (fun i => paint n ((ids π).idxOf i))).Perm [0,1,2]) := by
  refine ⟨support rs inc distinct,?_,fun ok => ⟨_,ok⟩⟩
  intro yes
  let w := fun j => log 2 / log (j+2)
  have one := prod 1 1 (by decide) (by decide)
  simp only [Nat.one_mul] at one
  have positive (i : Nat) : 0 < log (i+2) := by
    have := grow 1 (i+2) (by decide) (by omega)
    grind
  have dec (i j : Nat) (lt : i < j) : w j < w i :=
    quotientDec (log 2) (log (i+2)) (log (j+2)) (positive 0) (positive i)
      (grow _ _ (by omega) (by omega))
  have mono (i j : Nat) (le : i ≤ j) : w j ≤ w i := by
    by_cases e : i=j
    · subst i; exact le_refl _
    have := dec i j (by omega); grind
  have conv (i : Nat) : w (i+1) - w (i+2) ≤ w i - w (i+1) := by
    apply quotientConv (log 2) (log (i+2)) (log (i+1+2)) (log (i+2+2))
      (positive 0) (positive i) (grow _ _ (by omega) (by omega)) (grow _ _ (by omega) (by omega))
    have h : (i+2+2)*(i+2) < (i+1+2)*(i+1+2) := by
      have e : (i+2+2)*(i+2)+1 = (i+1+2)*(i+1+2) := by grind
      omega
    have p := grow _ _ (Nat.mul_pos (by omega) (by omega)) h
    rw [prod _ _ (by omega) (by omega),prod _ _ (by omega) (by omega)] at p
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
  rw [show n-1+1 = n by omega,show 2*n-1+1 = 2*n by omega] at a
  let D := w (2*n-1) - w (2*n)
  change ε+ε < D at precision
  let d := (D - (ε+ε))/2
  have eq : d+d = D - (ε+ε) := by unfold d; grind
  have pos : 0 < d := by grind
  let W := fun j => if j < 3*n then est j else w j
  have close (j : Nat) : w j - ε ≤ W j ∧ W j ≤ w j + ε := by
    unfold W
    split
    · exact accurate j (by omega)
    grind
  let u := w n + ε + d
  let v := w (2*n) + ε + d
  have h : v < u := by
    have := dec n (2*n) (by omega)
    unfold v u
    grind
  have margin (j : Nat) : Margin u v d (W j) (block n j) := by
    have bounds := close j
    unfold u v block
    unfold D at eq
    split
    · have := mono j (n-1) (by omega)
      simp only [Margin]; grind
    split
    · have left := mono n j (by omega)
      have right := mono j (2*n-1) (by omega)
      simp only [Margin]; constructor <;> grind only
    have := mono (2*n) j (by omega)
    simp only [Margin]; grind
  have sep (j : Nat) : Zone u v ⟨W j,block n j,Level.first⟩ := by
    exact zoneOfMargin _ _ _ _ pos _ (margin j)
  obtain ⟨order,po,hit⟩ :=
    (equivalence n W u v h sep rs _ len List.nodup_range inc distinct).2.mpr yes
  obtain ⟨σ,bs,rfl⟩ := decodeOrder order po
  have bridge (τ : Fin (3*n) → Fin (3*n)) (bt : bij τ) :
      score n W rs (ids τ) = 4 * matrixScore W rs τ := by
    rw [sameScore n W rs len inc distinct τ bt]
    exact scoreIdentity n W _ (allRanks n rs _ _ len List.nodup_range inc distinct (encodeOrder τ bt))
  rw [bridge σ bs] at hit
  have g := allRanks n rs _ _ len List.nodup_range inc distinct (encodeOrder π b)
  have ok : ∀ r ∈ rs.map (ranked (ids π)), proper n r := by
    apply Classical.byContradiction
    intro bad
    have gap : score n W rs (ids π) + (d+d) ≤ ceiling n W :=
      doubledGap n W u v d h pos margin _ g bad
    have agree (τ : Fin (3*n) → Fin (3*n)) : matrixScore W rs τ = matrixScore est rs τ := by
      unfold matrixScore
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      simp [W,j.isLt]
    rw [bridge π b,← hit,agree π,agree σ,eq] at gap
    have opt : 4 * matrixScore est rs σ < 4 * matrixScore est rs π + (D - (ε+ε)) :=
      near σ bs
    grind
  intro r hr
  exact extract n (ids π) r (ok _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
#print axioms perturbedMatrixTest
end Slots.Graph

namespace Slots.Graph
open Level
theorem weakLoss (u v d w : K) (h : v < u) (p : 0 ≤ d) (i a : Level)
    (m : Margin u v d w i) :
    let s : Slot K := ⟨w,i,a⟩
    net u v Slot.actual s ≤ net u v Slot.ideal s ∧
    (i ≠ a → net u v Slot.actual s + d ≤ net u v Slot.ideal s) := by
  cases i <;> cases a <;> simp [Margin,net,value,gain,price] at * <;> grind

theorem weakStability (n : Nat) (w : Nat → K) (u v d : K) (h : v < u) (p : 0 ≤ d)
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
      have a := weakLoss u v d _ h p _ first (sep r.x)
      have b := weakLoss u v d _ h p _ second (sep r.y)
      have c := weakLoss u v d _ h p _ third (sep r.z)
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

-- Document order AB, CD, AC, BD, AD, BC.
def tetra : List Vertex := [⟨0,2,4⟩,⟨0,3,5⟩,⟨1,2,5⟩,⟨1,3,4⟩]
def cross : Fin 6 → Fin 6 := fun i => if i = 3 then 4 else if i = 4 then 3 else i

theorem crossBij : bij cross := by
  have inv : ∀ i, cross (cross i) = i := by intro i; unfold cross; split <;> grind
  exact ⟨fun i j e => by rw [← inv i, e, inv],fun i => ⟨cross i,inv i⟩⟩

theorem tetraInc : (tetra.flatMap edges).Perm (List.range 6 ++ List.range 6) := by
  decide
theorem tetraDistinct : ∀ r ∈ tetra, (edges r).Nodup := by
  simp [tetra,edges]
omit [OrderedAdd K] in
theorem tetraScore (w : Nat → K) (π : Fin 6 → Fin 6) (b : bij π) :
    4 * matrixScore w tetra π =
    (((tetra.map (ranked (ids π))).flatMap (row 2 w)).map (value Slot.actual)).sum := by
  rw [sameScore 2 w tetra rfl tetraInc tetraDistinct π b]
  exact (scoreIdentity 2 w _ (allRanks 2 tetra _ _ rfl List.nodup_range tetraInc tetraDistinct
    (encodeOrder π b))).symm

omit [OrderedAdd K] in
theorem crossed (w : Nat → K) :
    4 * matrixScore w tetra cross + (w 3 - w 4) = ceiling 2 w := by
  rw [tetraScore w cross crossBij]
  have e : tetra.map (ranked (ids cross)) =
      [⟨0,2,3⟩,⟨0,4,5⟩,⟨1,2,5⟩,⟨1,3,4⟩] := by rfl
  rw [e]
  have c : (columns 2).flatMap (positions 2) = [0,2,4,1,3,5,0,2,4,1,3,5] := rfl
  unfold ceiling
  rw [c]
  simp [row,value,gain,block]
  grind

theorem tetraSharp (w : Nat → K) (mono : ∀ i j, i ≤ j → w j ≤ w i)
    (strict : w 4 < w 2) :
    (∀ d : Fin 6, ((List.finRange tetra.length).filter (rel tetra d)).length = 2) ∧
    (∀ r ∈ tetra, ((edges r).map (fun i => paint 2 i)).Perm [0,1,2]) ∧
    (¬ ∀ r ∈ tetra, ((edges r).map (fun i => paint 2 ((ids cross).idxOf i))).Perm [0,1,2]) ∧
    (∀ σ : Fin 6 → Fin 6, bij σ → matrixScore w tetra σ ≤ matrixScore w tetra (id : Fin 6 → Fin 6)) ∧
    4 * matrixScore w tetra (id : Fin 6 → Fin 6) = 4 * matrixScore w tetra cross + (w 3 - w 4) := by
  have hb : bij (id : Fin 6 → Fin 6) := ⟨fun _ _ e => e,fun i => ⟨i,rfl⟩⟩
  have hit : 4 * matrixScore w tetra (id : Fin 6 → Fin 6) = ceiling 2 w := by
    rw [tetraScore w id hb]
    have e : tetra.map (ranked (ids (id : Fin 6 → Fin 6))) = tetra := rfl
    rw [e]
    have c : (columns 2).flatMap (positions 2) = [0,2,4,1,3,5,0,2,4,1,3,5] := rfl
    unfold ceiling
    rw [c]
    simp [tetra,row,value,gain,block]
    grind
  refine ⟨support tetra tetraInc tetraDistinct,?_,?_,?_,hit.trans (crossed w).symm⟩
  · simp [tetra]
    decide
  · intro ok
    have b := ok ⟨0,2,4⟩ (by simp [tetra])
    have bad : ¬ ([0,1,1] : List Nat).Perm [0,1,2] := by decide
    exact bad b
  intro σ bs
  have sep (j : Nat) : Margin (w 2) (w 4) 0 (w j) (block 2 j) := by
    unfold block
    split
    · have := mono j 2 (by omega)
      simp only [Margin]; grind
    split
    · have := mono 2 j (by omega)
      have := mono j 4 (by omega)
      simp only [Margin]; grind
    have := mono 4 j (by omega)
    simp only [Margin]; grind
  have g := allRanks 2 tetra _ _ rfl List.nodup_range tetraInc tetraDistinct (encodeOrder σ bs)
  have bound := weakStability 2 w _ _ 0 strict (le_refl _) sep _ g
  have zero (l : List Vertex) : (l.map (charge 2 (0:K))).sum = 0 := by
    induction l with
    | nil => rfl
    | cons r l ih => simp [charge] at ih ⊢; grind
  rw [zero,← tetraScore w σ bs,← hit] at bound
  grind
#print axioms tetraSharp
end Slots.Graph

namespace Slots.Graph

def inward (w : Nat → K) (ε : K) (j : Nat) :=
  if j = 3 then w 3 - ε else if j = 4 then w 4 + ε else w j

theorem sharpTradeoff (w : Nat → K) (dec : ∀ i j, i < j → w j < w i)
    (ε : K) (p : 0 ≤ ε) (cap : ε+ε ≤ w 3 - w 4) :
    let W := inward w ε
    (∀ j, w j - ε ≤ W j ∧ W j ≤ w j + ε) ∧
    (∀ σ : Fin 6 → Fin 6, bij σ → matrixScore W tetra σ ≤ matrixScore W tetra (id : Fin 6 → Fin 6)) ∧
    (4 * matrixScore W tetra (id : Fin 6 → Fin 6) =
      4 * matrixScore W tetra cross + (w 3 - w 4 - (ε+ε))) ∧
    (ε+ε = w 3 - w 4 → ∀ σ : Fin 6 → Fin 6, bij σ →
       matrixScore W tetra σ ≤ matrixScore W tetra cross) := by
  intro W
  have mono (i j : Nat) (le : i ≤ j) : W j ≤ W i := by
    by_cases e : i = j
    · subst i; exact le_refl _
    have a := dec i j (by omega)
    unfold W inward
    have b : i < 3 → w 3 < w i := dec i 3
    have c : 4 < j → w j < w 4 := dec 4 j
    split <;> split <;> grind
  have strict : W 4 < W 2 := by
    have := dec 2 3 (by decide)
    change w 4 + ε < w 2
    grind
  obtain ⟨_,_,_,opt,eq⟩ := tetraSharp W mono strict
  have gap : W 3 - W 4 = w 3 - w 4 - (ε+ε) := by
    change w 3 - ε - (w 4 + ε) = _
    grind
  rw [gap] at eq
  refine ⟨?_,opt,eq,?_⟩
  · intro j
    unfold W inward
    split <;> grind
  intro tie σ bs
  have := opt σ bs
  grind
#print axioms sharpTradeoff
end Slots.Graph
