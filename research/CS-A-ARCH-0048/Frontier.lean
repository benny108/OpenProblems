import Mathlib.Algebra.Order.Ring.Rat
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0048.
namespace Frontier
structure Row where
  labels : ℕ
  span : ℚ
  peak : ℚ
  risk : ℚ

def Le (a b : Row) : Prop :=
  a.labels = b.labels ∧ b.span ≤ a.span ∧ a.peak ≤ b.peak ∧ a.risk ≤ b.risk
instance (a b : Row) : Decidable (Le a b) := by unfold Le; infer_instance

def join (a b : Row) : Row :=
  ⟨a.labels+b.labels,a.span+b.span,max a.peak b.peak,a.risk+b.risk⟩

theorem refl (a : Row) : Le a a := ⟨rfl,le_rfl,le_rfl,le_rfl⟩
theorem trans {a b c : Row} (h : Le a b) (g : Le b c) : Le a c :=
  ⟨h.1.trans g.1,g.2.1.trans h.2.1,h.2.2.1.trans g.2.2.1,h.2.2.2.trans g.2.2.2⟩

def keep (a : Row) (xs : List Row) : List Row :=
  if ∃ b ∈ xs, Le b a then xs else a :: xs.filter (fun b => decide (¬ Le a b))

def Covers (xs ys : List Row) :=
  (∀ x ∈ xs, x ∈ ys) ∧ ∀ y ∈ ys, ∃ x ∈ xs, Le x y

theorem step (a : Row) (xs ys : List Row) (h : Covers xs ys) :
    Covers (keep a xs) (a::ys) := by
  unfold keep
  split
  · rename_i e
    refine ⟨fun x hx => List.mem_cons_of_mem _ (h.1 x hx),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact e
    · exact h.2 y hy
  · constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.1 x (List.mem_filter.mp hx).1)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨_,List.mem_cons_self,refl _⟩
      obtain ⟨x,hx,l⟩ := h.2 y hy
      by_cases e : Le a x
      · exact ⟨a,List.mem_cons_self,trans e l⟩
      · exact ⟨x,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx,decide_eq_true e⟩),l⟩

def prune (xs : List Row) := xs.foldr keep []
theorem sound (xs : List Row) : Covers (prune xs) xs := by
  induction xs with
  | nil => simp [Covers,prune]
  | cons a xs ih => exact step a _ _ ih

def extend (options xs : List Row) := options.flatMap fun a => xs.map (join a)
def all : List (List Row) → List Row
  | [] => [⟨0,0,0,0⟩]
  | a::rest => extend a (all rest)
def dp : List (List Row) → List Row
  | [] => [⟨0,0,0,0⟩]
  | a::rest => prune (extend a (dp rest))

theorem exactDP (ms : List (List Row)) : Covers (dp ms) (all ms) := by
  induction ms with
  | nil => exact ⟨fun _ h => h,fun x h => ⟨x,h,refl x⟩⟩
  | cons m ms ih =>
    have p := sound (extend m (dp ms))
    constructor
    · intro x hx
      obtain ⟨a,ha,hx'⟩ := List.mem_flatMap.mp (p.1 x hx)
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx'
      exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,ih.1 b hb,rfl⟩⟩
    · intro y hy
      obtain ⟨a,ha,hy'⟩ := List.mem_flatMap.mp hy
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy'
      obtain ⟨c,hc,h⟩ := ih.2 b hb
      obtain ⟨x,hx,l⟩ := p.2 (join a c)
        (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨c,hc,rfl⟩⟩)
      exact ⟨x,hx,trans l ⟨congrArg (a.labels + ·) h.1,add_le_add_right h.2.1 _,
        max_le_max le_rfl h.2.2.1,add_le_add_right h.2.2.2 _⟩⟩

def meets (budget : ℕ) (r e d : ℚ) (x : Row) :=
  x.labels = budget ∧ r ≤ x.span ∧ x.peak ≤ e ∧ x.risk ≤ d
theorem frontier (ms : List (List Row)) (budget : ℕ) (r e d : ℚ) :
    (∃ x ∈ dp ms, meets budget r e d x) ↔
    ∃ y ∈ all ms, meets budget r e d y := by
  have h := exactDP ms
  constructor
  · rintro ⟨x,hx,t⟩
    exact ⟨x,h.1 x hx,t⟩
  · rintro ⟨y,hy,b,s,p,q⟩
    obtain ⟨x,hx,l⟩ := h.2 y hy
    exact ⟨x,hx,l.1.trans b,s.trans l.2.1,l.2.2.1.trans p,l.2.2.2.trans q⟩

def survival (p : ℕ) (x : ℚ) := 1 / x^p
def loss (p : ℕ) (x y : ℚ) :=
  (survival p x + survival p y - 2*survival p ((x+y)/2))/(p+1)
def bin (p i f : ℕ) (last : Bool) : Row :=
  let q : ℕ := 2^f
  let level := fun j : ℕ => (2:ℚ)^i * (1 + (j:ℚ)/q)
  let m := if last then q-1 else q
  let gaps := ((List.range m).map fun j => loss p (level j) (level (j+1))).sum
  ⟨q, if last then level m else 0, if m = 0 then 0 else 1/(2*(q:ℚ)+1),
   gaps + if last then survival p (level m)/(p+1) else 0⟩

def menus (bits n p : ℕ) :=
  (List.range n).map fun i => (List.range (bits+1)).map fun f =>
    bin p i f (decide (i+1 = n))

theorem fullCube (bits n p : ℕ) (r e d : ℚ) :
    (∃ x ∈ dp (menus bits n p), meets (2^bits) r e d x) ↔
    ∃ y ∈ all (menus bits n p), meets (2^bits) r e d y :=
  frontier _ _ _ _ _
end Frontier
#print axioms Frontier.fullCube
