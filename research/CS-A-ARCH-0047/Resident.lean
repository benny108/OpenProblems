import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

/- CS-A-ARCH-0047, OP-AS3633. Classical quantized GEMM with explicit
   packed and expanded storage. Bin Huang (@benny108), assisted by Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
noncomputable section

abbrev Pair := ℕ × ℕ
abbrev Job := ℕ × ℕ × ℕ

structure Layer where
  B : ℕ
  groups : ℕ
  N : ℕ
  A : ℕ
  w : ℕ
  M : ℕ
  sparse : Bool
  pos : 0 < B ∧ 0 < groups ∧ 0 < N ∧ 0 < w ∧ w < A ∧ 0 < M

def span (s : Layer) : ℕ := if s.sparse then 4 else 1
def live (s : Layer) : ℕ := if s.sparse then 2 else 1
def K (s : Layer) := s.groups * span s
def packed (s : Layer) := live s * s.w + if s.sparse then 3 else 0
def expanded (s : Layer) := live s * s.A + if s.sparse then 4 else 0
def values (s : Layer) := s.groups * s.N * live s
def macs (s : Layer) := s.B * values s

structure Mask (s : Layer) where
  atGroup : Pair → Finset ℕ
  valid : ∀ g n, g < s.groups → n < s.N →
    atGroup (g,n) ⊆ range (span s) ∧ (atGroup (g,n)).card = live s

-- x is indexed by row and absolute reduction coordinate, weights by group
-- and column, y by row and column. No prescribed tile geometry.
structure Frame where
  x : Finset Pair
  p : Finset Pair
  d : Finset Pair
  y : Finset Pair
  work : Finset Job
  deriving DecidableEq

def empty : Frame := ⟨∅,∅,∅,∅,∅⟩
def jobs (s : Layer) := range s.B ×ˢ range s.groups ×ˢ range s.N
def footprint (s : Layer) (f : Frame) :=
  s.A*(f.x.card + f.y.card) + packed s*f.p.card + expanded s*f.d.card

def ready {s : Layer} (mask : Mask s) (prev f : Frame) : Prop :=
  footprint s f ≤ s.M ∧
  f.x ⊆ range s.B ×ˢ range (K s) ∧
  f.y ⊆ range s.B ×ˢ range s.N ∧
  f.p ⊆ range s.groups ×ˢ range s.N ∧
  f.d ⊆ range s.groups ×ˢ range s.N ∧
  (f.d \ prev.d) ⊆ f.p ∧
  ∀ t ∈ f.work, (t.2.1,t.2.2) ∈ f.d ∧ (t.1,t.2.2) ∈ f.y ∧
    ∀ a ∈ mask.atGroup (t.2.1,t.2.2), (t.1,t.2.1*span s+a) ∈ f.x

-- Pairs of consecutive frames include the cold start.
def edges (l : List Frame) := (empty :: l).zip l

def schedule {s : Layer} (mask : Mask s) (l : List Frame) :=
  (∀ e ∈ edges l, ready mask e.1 e.2) ∧
  l.toFinset.biUnion Frame.work = jobs s ∧
  (l.map (fun f => f.work.card)).sum = (jobs s).card

def runs (get : Frame → Finset Pair) (l : List Frame) :=
  ((edges l).map (fun e => (get e.2 \ get e.1).card)).sum

-- Charge one final write per output and a store and reload per interruption.
def bits (s : Layer) (l : List Frame) :=
  s.A*(runs Frame.x l + (2*runs Frame.y l - s.B*s.N)) + packed s*runs Frame.p l
def decodes (s : Layer) (l : List Frame) := live s*runs Frame.d l
def port (s : Layer) (l : List Frame) :=
  bits s l + s.A*(5*macs s + 4*decodes s l)

structure Rates where
  H : ℝ
  R : ℝ
  F : ℝ
  D : ℝ
  pos : 0 < H ∧ 0 < R ∧ 0 < F ∧ 0 < D

def score (s : Layer) (r : Rates) (l : List Frame) :=
  max (bits s l / r.H) (max (port s l / r.R)
    (max (macs s / r.F) (decodes s l / r.D)))

def room (s : Layer) :=
  max (packed s + expanded s) (expanded s + s.A*(live s+1)) ≤ s.M

def cold (s : Layer) :=
  s.A*s.B*(K s + s.N) + packed s*s.groups*s.N

def law (s : Layer) (p : ℝ) : ℝ :=
  cold s + (s.A : ℝ)*macs s * max (s.A / (s.M : ℝ)) (Real.sqrt (p/s.M))

def predicted (s : Layer) (r : Rates) :=
  let p := max (s.w : ℝ) (min (s.A : ℝ) (r.H/r.D))
  max (law s p / r.H) (max ((s.A : ℝ)*macs s / r.R)
    (max (macs s / r.F) (values s / r.D)))

def Tight : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Layer) (mask : Mask s),
    (room s ↔ ∃ l, schedule mask l) ∧
    (room s →
      (∀ l, schedule mask l → law s s.w ≤ C*bits s l) ∧
      (∃ l, schedule mask l ∧ (bits s l : ℝ) ≤ C*law s s.w) ∧
      ∀ r : Rates, (∀ l, schedule mask l → predicted s r ≤ C*score s r l) ∧
        ∃ l, schedule mask l ∧ score s r l ≤ C*predicted s r)

-- Break score ties by minimum traffic so redundant transfers cannot
-- manufacture a memory bottleneck. Include ties between resources.
def memory {s : Layer} (mask : Mask s) (r : Rates) :=
  ∃ l, schedule mask l ∧ score s r l = bits s l / r.H ∧
    ∀ l', schedule mask l' → score s r l ≤ score s r l' ∧
      (score s r l = score s r l' → bits s l ≤ bits s l')

def universal (threshold : ℕ → ℕ → ℕ → ℝ → WithTop ℕ) :=
  ∀ (s : Layer) (mask : Mask s) (r : Rates), room s →
    (memory mask r ↔ (s.B : WithTop ℕ) ≤ threshold s.w s.A s.M (r.F/r.H))

-- Count each reduction coordinate once across all columns of a group.
def used {s : Layer} (mask : Mask s) :=
  ∑ g ∈ range s.groups, ((range s.N).biUnion (fun n => mask.atGroup (g,n))).card

def necessary {s : Layer} (mask : Mask s) :=
  s.A*s.B*(used mask + s.N) + packed s*s.groups*s.N

-- Exact boundary when the working set fits, including 2:4 masks.
def resident (s : Layer) :=
  cold s + expanded s*s.groups*s.N ≤ s.M

def Boundary : Prop :=
  (¬ ∃ threshold, universal threshold) ∧
  ∀ (s : Layer) (mask : Mask s) (r : Rates), resident s →
    (memory mask r ↔
      max (((necessary mask : ℝ) + s.A*(5*(macs s : ℝ)+4*values s))/r.R)
        (max (macs s / r.F) (values s / r.D)) ≤ necessary mask / r.H)

def OpenProblem : Prop := Tight ∧ Boundary
end
end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset

theorem everResident (get : Frame → Finset Pair) (l : List Frame) (prev : Frame) :
    (l.toFinset.biUnion get \ get prev).card ≤
    (((prev :: l).zip l).map (fun e => (get e.2 \ get e.1).card)).sum := by
  induction l generalizing prev with
  | nil => simp
  | cons a l ih =>
    simp only [List.toFinset_cons,biUnion_insert,List.zip_cons_cons,List.map_cons,List.sum_cons]
    have sub : (get a ∪ l.toFinset.biUnion get) \ get prev ⊆
        (get a \ get prev) ∪ (l.toFinset.biUnion get \ get a) := by
      intro u hu
      simp only [mem_union,mem_sdiff] at hu ⊢
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (ih a) _))

theorem coldRuns (get : Frame → Finset Pair) (h : get empty = ∅) (l : List Frame) :
    (l.toFinset.biUnion get).card ≤ runs get l := by
  simpa only [h,sdiff_empty,runs,edges] using everResident get l empty

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def lanes (m : Mask s) (g : ℕ) :=
  (range s.N).biUnion (fun n => m.atGroup (g,n))
def coords (m : Mask s) :=
  (range s.groups).biUnion (fun g => (lanes m g).image (fun a => g*span s+a))

theorem laneLt {g a : ℕ} (hg : g ∈ range s.groups) (ha : a ∈ lanes mask g) :
    a < span s := by
  obtain ⟨n,hn,h⟩ := mem_biUnion.mp ha
  exact mem_range.mp ((mask.valid g n (mem_range.mp hg) (mem_range.mp hn)).1 h)

theorem coordLt {g a : ℕ} (ha : a < span s) :
    g*span s + a < (g+1)*span s := by rw [add_mul,one_mul];omega

theorem coordSub (m : Mask s) : coords m ⊆ range (K s) := by
  intro i h
  obtain ⟨g,hg,p⟩ := mem_biUnion.mp h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp p
  exact mem_range.mpr ((coordLt (laneLt hg ha)).trans_le
    (Nat.mul_le_mul_right _ (mem_range.mp hg)))

theorem coordCard (m : Mask s) : (coords m).card = used m := by
  unfold coords used
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro k a b
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,eq⟩ := mem_image.mp b
    rcases lt_or_gt_of_ne ne with l|l
    · have := (coordLt (g:=i) (laneLt hi hx)).trans_le (Nat.mul_le_mul_right _ l)
      omega
    · have := (coordLt (g:=j) (laneLt hj hy)).trans_le (Nat.mul_le_mul_right _ l)
      omega

theorem getEdge {f : Frame} (hf : f ∈ l) (prev : Frame) :
    ∃ u, (u,f) ∈ (prev :: l).zip l := by
  induction l generalizing prev with
  | nil => contradiction
  | cons a l ih =>
    rw [List.zip_cons_cons]
    rcases List.mem_cons.mp hf with rfl|h
    · exact ⟨prev,List.mem_cons_self⟩
    obtain ⟨u,b⟩ := ih h a
    exact ⟨u,List.mem_cons_of_mem _ b⟩

theorem packedBefore {p : Pair} {prev : Frame}
    (ok : ∀ e ∈ (prev :: l).zip l, ready mask e.1 e.2)
    (hd : p ∈ l.toFinset.biUnion Frame.d) (no : p ∉ prev.d) :
    p ∈ l.toFinset.biUnion Frame.p := by
  induction l generalizing prev with
  | nil => simp at hd
  | cons a l ih =>
    simp only [List.toFinset_cons,biUnion_insert,mem_union] at hd ⊢
    rw [List.zip_cons_cons] at ok
    by_cases h : p ∈ a.d
    · exact Or.inl ((ok _ List.mem_cons_self).2.2.2.2.2.1 (mem_sdiff.mpr ⟨h,no⟩))
    exact Or.inr (ih (fun e he => ok e (List.mem_cons_of_mem _ he)) (hd.resolve_left h) h)

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem operands (h : schedule mask l) {i g n : ℕ}
    (hi : i ∈ range s.B) (hg : g ∈ range s.groups) (hn : n ∈ range s.N) :
    (g,n) ∈ l.toFinset.biUnion Frame.d ∧ (i,n) ∈ l.toFinset.biUnion Frame.y ∧
    ∀ a ∈ mask.atGroup (g,n), (i,g*span s+a) ∈ l.toFinset.biUnion Frame.x := by
  have t : (i,g,n) ∈ l.toFinset.biUnion Frame.work := by
    rw [h.2.1];exact mem_product.mpr ⟨hi,mem_product.mpr ⟨hg,hn⟩⟩
  obtain ⟨f,hf,b⟩ := mem_biUnion.mp t
  obtain ⟨prev,he⟩ := getEdge (List.mem_toFinset.mp hf) empty
  obtain ⟨d,y,x⟩ := (h.1 _ he).2.2.2.2.2.2 _ b
  exact ⟨mem_biUnion.mpr ⟨f,hf,d⟩,mem_biUnion.mpr ⟨f,hf,y⟩,
    fun a ha => mem_biUnion.mpr ⟨f,hf,x a ha⟩⟩

theorem coldLower (h : schedule mask l) :
    necessary mask ≤ bits s l ∧ values s ≤ decodes s l := by
  have wd : range s.groups ×ˢ range s.N ⊆ l.toFinset.biUnion Frame.d := by
    rintro ⟨g,n⟩ he
    obtain ⟨a,b⟩ := mem_product.mp he
    exact (operands h (mem_range.mpr s.pos.1) a b).1
  have wp : range s.groups ×ˢ range s.N ⊆ l.toFinset.biUnion Frame.p :=
    fun _ hx => packedBefore (prev:=empty) h.1 (wd hx) (by simp [empty])
  have wy : range s.B ×ˢ range s.N ⊆ l.toFinset.biUnion Frame.y := by
    rintro ⟨i,n⟩ he
    obtain ⟨a,b⟩ := mem_product.mp he
    exact (operands h a (mem_range.mpr s.pos.2.1) b).2.1
  have wx : range s.B ×ˢ coords mask ⊆ l.toFinset.biUnion Frame.x := by
    rintro ⟨i,j⟩ he
    obtain ⟨a,b⟩ := mem_product.mp he
    obtain ⟨g,hg,c⟩ := mem_biUnion.mp b
    obtain ⟨z,hz,eq⟩ := mem_image.mp c
    obtain ⟨n,hn,t⟩ := mem_biUnion.mp hz
    change g * span s + z = j at eq
    exact eq ▸ (operands h a hg hn).2.2 z t
  have x := (card_le_card wx).trans (coldRuns Frame.x rfl l)
  have y := (card_le_card wy).trans (coldRuns Frame.y rfl l)
  have p := (card_le_card wp).trans (coldRuns Frame.p rfl l)
  have d := (card_le_card wd).trans (coldRuns Frame.d rfl l)
  simp only [card_product,card_range,coordCard] at x y p d
  constructor
  · rw [necessary,bits,mul_assoc s.A,mul_assoc (packed s),mul_add s.B]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add x (by omega)))
      (Nat.mul_le_mul_left _ p)
  · rw [values,decodes,mul_comm]
    exact Nat.mul_le_mul_left _ d

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def whole (m : Mask s) : Frame :=
  ⟨range s.B ×ˢ coords m, range s.groups ×ˢ range s.N,range s.groups ×ˢ range s.N,
    range s.B ×ˢ range s.N,jobs s⟩

theorem wholeOk (m : Mask s) (h : resident s) : schedule m [whole m] := by
  have left : (whole m).x ⊆ range s.B ×ˢ range (K s) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨a,coordSub m b⟩
  have fits : footprint s (whole m) ≤ s.M := by
    have l := card_le_card (coordSub m)
    rw [card_range] at l
    simp only [footprint,whole,card_product,card_range]
    apply le_trans _ h
    unfold cold
    calc
      _ ≤ s.A*(s.B*K s+s.B*s.N)+packed s*(s.groups*s.N)+expanded s*(s.groups*s.N) := by
        gcongr
      _ = _ := by ring
  refine ⟨?_,by simp [whole],by simp [whole]⟩
  intro e he
  simp [edges] at he
  subst e
  refine ⟨fits,left,Subset.rfl,Subset.rfl,Subset.rfl,sdiff_subset,?_⟩
  rintro ⟨i,g,n⟩ hj
  obtain ⟨hi,t⟩ := mem_product.mp hj
  obtain ⟨hg,hn⟩ := mem_product.mp t
  refine ⟨t,mem_product.mpr ⟨hi,hn⟩,?_⟩
  intro a ha
  exact mem_product.mpr ⟨hi,mem_biUnion.mpr ⟨g,hg,mem_image.mpr
    ⟨a,mem_biUnion.mpr ⟨n,hn,ha⟩,rfl⟩⟩⟩

theorem wholeCost (m : Mask s) :
    bits s [whole m] = necessary m ∧ decodes s [whole m] = values s := by
  simp only [bits,decodes,runs,edges,empty,whole,List.zip_cons_cons,List.zip_nil_right,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,sdiff_empty,
    card_product,card_range,coordCard,necessary,values]
  rw [show 2*(s.B*s.N) - s.B*s.N = s.B*s.N by omega]
  constructor <;> ring

theorem best (r : Rates) (h : schedule mask l) :
    score s r [whole mask] ≤ score s r l := by
  obtain ⟨x,y⟩ := coldLower h
  obtain ⟨a,b⟩ := wholeCost mask
  have hb := a.le.trans x
  have hd := b.le.trans y
  obtain ⟨u,v,_,z⟩ := r.pos
  unfold score port
  gcongr

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem residentRule (m : Mask s) (r : Rates) (h : resident s) :
    memory m r ↔
      max (((necessary m : ℝ) + s.A*(5*(macs s : ℝ)+4*values s))/r.R)
        (max (macs s / r.F) (values s / r.D)) ≤ necessary m / r.H := by
  have alt : memory m r ↔ score s r [whole m] = bits s [whole m] / r.H := by
    constructor
    · rintro ⟨t,ht,eq,p⟩
      have a := p _ (wholeOk m h)
      have e := le_antisymm a.1 (best r ht)
      rw [← e,eq,le_antisymm (a.2 e) ((wholeCost m).1.le.trans (coldLower ht).1)]
    · exact fun e => ⟨_,wholeOk m h,e,fun _ ht =>
        ⟨best r ht,fun _ => (wholeCost m).1.le.trans (coldLower ht).1⟩⟩
  rw [alt,score,max_eq_left_iff,port,(wholeCost m).1,(wholeCost m).2]
  push_cast
  rfl

def dense (d : ℕ) (h : 0 < d) : Layer :=
  ⟨3,d,d,16,4,65536,false,by omega⟩

def denseMask (d : ℕ) (h : 0 < d) : Mask (dense d h) :=
  ⟨fun _ => {0},by intros;simp [span,live,dense]⟩

theorem denseUsed (d : ℕ) (h : 0 < d) : used (denseMask d h) = d := by
  have e : (range d).biUnion (fun _ => ({0} : Finset ℕ)) = {0} := by
    ext i
    simp only [mem_biUnion,mem_singleton]
    exact ⟨fun ⟨_,_,b⟩ => b,fun a => ⟨0,mem_range.mpr h,a⟩⟩
  simp [used,denseMask,dense,e]

noncomputable def testRates : Rates := ⟨1,10000,1/4,1,by norm_num⟩

theorem boundaryAnswer : Boundary := by
  refine ⟨?_,fun _ m r h => residentRule m r h⟩
  rintro ⟨f,p⟩
  have u (d : ℕ) (hd : 0 < d) (hr : resident (dense d hd)) :
      (3 : WithTop ℕ) ≤ f 4 16 65536 (testRates.F/testRates.H) ↔
      max (((((16*3*(d+d)+4*d*d : ℕ) : ℝ)) +
        16*(5*(3*((d:ℝ)*d))+4*((d:ℝ)*d)))/10000)
        (max ((3*((d:ℝ)*d))/(1/4)) ((d:ℝ)*d)) ≤ ((16*3*(d+d)+4*d*d : ℕ) : ℝ) := by
    have q := (p _ (denseMask d hd) testRates (by norm_num [room,max_def,packed,expanded,live,dense])).symm.trans
      (residentRule _ _ hr)
    unfold necessary at q
    rw [denseUsed] at q
    norm_num [dense,testRates,macs,values,packed,live] at q ⊢
    exact q
  have a := u 8 (by decide) (by unfold resident;decide)
  have b := u 16 (by decide) (by unfold resident;decide)
  have e := a.symm.trans b
  norm_num [max_def] at e

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def inputs (m : Mask s) (t : Job) :=
  (m.atGroup (t.2.1,t.2.2)).image (fun a => (t.1,t.2.1*span s+a))
theorem inputSize (m : Mask s) {t : Job} (ht : t ∈ jobs s) :
    (inputs m t).card = live s := by
  obtain ⟨g,n⟩ := mem_product.mp (mem_product.mp ht).2
  unfold inputs
  rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel (Prod.mk.inj h).2)]
  exact (m.valid _ _ (mem_range.mp g) (mem_range.mp n)).2

theorem oneDecode {p : Pair} {prev : Frame}
    (ok : ∀ e ∈ (prev :: l).zip l, ready mask e.1 e.2)
    (hd : p ∈ l.toFinset.biUnion Frame.d) (no : p ∉ prev.d) :
    packed s + expanded s ≤ s.M := by
  induction l generalizing prev with
  | nil => simp at hd
  | cons a l ih =>
    simp only [List.toFinset_cons,biUnion_insert,mem_union] at hd
    rw [List.zip_cons_cons] at ok
    by_cases h : p ∈ a.d
    · have q : ready mask prev a := ok _ List.mem_cons_self
      have b := q.2.2.2.2.2.1 (mem_sdiff.mpr ⟨h,no⟩)
      have pd : 1 ≤ a.d.card := card_pos.mpr ⟨_,h⟩
      have pp : 1 ≤ a.p.card := card_pos.mpr ⟨_,b⟩
      apply le_trans _ q.1
      unfold footprint
      have z := Nat.mul_le_mul_left (expanded s) pd
      have y := Nat.mul_le_mul_left (packed s) pp
      simp only [mul_one] at z y
      omega
    exact ih (fun e he => ok e (List.mem_cons_of_mem _ he)) (hd.resolve_left h) h

theorem roomNeeded (h : schedule mask l) : room s := by
  have hj : (0,0,0) ∈ jobs s := mem_product.mpr ⟨mem_range.mpr s.pos.1,
    mem_product.mpr ⟨mem_range.mpr s.pos.2.1,mem_range.mpr s.pos.2.2.1⟩⟩
  have ht := hj
  rw [← h.2.1] at ht
  obtain ⟨a,ha,t⟩ := mem_biUnion.mp ht
  obtain ⟨prev,he⟩ := getEdge (List.mem_toFinset.mp ha) empty
  have q : ready mask prev a := h.1 _ he
  obtain ⟨d,y,x⟩ := q.2.2.2.2.2.2 _ t
  have sub : inputs mask (0,0,0) ⊆ a.x := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact x _ hv
  have wx := card_le_card sub
  rw [inputSize mask hj] at wx
  have wy : 1 ≤ a.y.card := card_pos.mpr ⟨_,y⟩
  have wd : 1 ≤ a.d.card := card_pos.mpr ⟨_,d⟩
  refine max_le (oneDecode (prev:=empty) h.1 (mem_biUnion.mpr ⟨a,ha,d⟩) (by simp [empty])) ?_
  apply le_trans _ q.1
  unfold footprint
  have z := Nat.mul_le_mul_left (expanded s) wd
  rw [mul_one] at z
  have := Nat.mul_le_mul_left s.A (Nat.add_le_add wx wy)
  omega

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def loadOne (t : Job) : Frame :=
  ⟨∅,{(t.2.1,t.2.2)},{(t.2.1,t.2.2)},∅,∅⟩
def computeOne (m : Mask s) (t : Job) : Frame :=
  ⟨inputs m t,∅,{(t.2.1,t.2.2)},{(t.1,t.2.2)},{t}⟩
def direct (m : Mask s) (v : List Job) :=
  v.flatMap (fun t => [loadOne t,computeOne m t])

theorem directTrace (m : Mask s) (h : room s) (v : List Job)
    (hv : ∀ t ∈ v, t ∈ jobs s) (prev : Frame) :
    (∀ e ∈ (prev :: direct m v).zip (direct m v), ready m e.1 e.2) ∧
    (direct m v).toFinset.biUnion Frame.work = v.toFinset ∧
    ((direct m v).map (fun f => f.work.card)).sum = v.length := by
  induction v generalizing prev with
  | nil => simp [direct]
  | cons t v ih =>
    obtain ⟨p,q,r⟩ := ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)) (computeOne m t)
    have ht := hv t List.mem_cons_self
    obtain ⟨i,gn⟩ := mem_product.mp ht
    obtain ⟨g,n⟩ := mem_product.mp gn
    have a : ready m prev (loadOne t) := by
      refine ⟨?_,empty_subset _,empty_subset _,singleton_subset_iff.mpr gn,
        singleton_subset_iff.mpr gn,sdiff_subset,by simp [loadOne]⟩
      simpa [loadOne,footprint] using (max_le_iff.mp h).1
    have b : ready m (loadOne t) (computeOne m t) := by
      refine ⟨?_,?_,singleton_subset_iff.mpr (mem_product.mpr ⟨i,n⟩),
        empty_subset _,singleton_subset_iff.mpr gn,by simp [loadOne,computeOne],?_⟩
      · simpa [footprint,computeOne,inputSize m ht,add_comm] using (max_le_iff.mp h).2
      · intro u hu
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
        exact mem_product.mpr ⟨i,coordSub m (mem_biUnion.mpr
          ⟨_,g,mem_image.mpr ⟨z,mem_biUnion.mpr ⟨_,n,hz⟩,rfl⟩⟩)⟩
      · intro j hj
        have eq : j = t := mem_singleton.mp hj
        subst j
        exact ⟨mem_singleton_self _,mem_singleton_self _,fun _ hu => mem_image_of_mem _ hu⟩
    rw [show direct m (t::v) = loadOne t :: computeOne m t :: direct m v by simp [direct]]
    refine ⟨?_,?_,?_⟩
    · simp only [List.zip_cons_cons,List.forall_mem_cons]
      exact ⟨a,b,p⟩
    · simp only [List.toFinset_cons,biUnion_insert,q]
      simp [loadOne,computeOne]
    · simp only [List.map_cons,List.sum_cons,r,List.length_cons]
      simp [loadOne,computeOne,Nat.add_comm]

theorem roomAnswer (s : Layer) (m : Mask s) : room s ↔ ∃ l, schedule m l := by
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := directTrace m h (jobs s).toList (by simp) empty
    exact ⟨_,a,by simpa using b,by simpa using c⟩
  · rintro ⟨l,hl⟩
    exact roomNeeded hl

end Boundless.Curated.CS_A_ARCH_0047
