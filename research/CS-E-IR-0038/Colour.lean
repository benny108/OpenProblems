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

theorem attain (n : Nat) (w : Nat → Rat) (u v : Rat) (h : v<u)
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
theorem colouredRanking (n : Nat) (w : Nat → Rat) (u v : Rat) (h : v<u)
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
