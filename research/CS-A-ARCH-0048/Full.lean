import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0048.
namespace Boundless.Curated.CS_A_ARCH_0048
open Finset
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
def keep (a : Row) (xs : List Row) : List Row :=
  if ∃ b ∈ xs, Le b a then xs else a :: xs.filter (fun b => decide (¬ Le a b))
def Covers (xs ys : List Row) :=
  (∀ x ∈ xs, x ∈ ys) ∧ ∀ y ∈ ys, ∃ x ∈ xs, Le x y
def prune (xs : List Row) := xs.foldr keep []
def extend (options xs : List Row) := options.flatMap fun a => xs.map (join a)
def all : List (List Row) → List Row
  | [] => [⟨0,0,0,0⟩]
  | a::rest => extend a (all rest)
def dp : List (List Row) → List Row
  | [] => [⟨0,0,0,0⟩]
  | a::rest => prune (extend a (dp rest))
def meets (budget : ℕ) (r e d : ℚ) (x : Row) :=
  x.labels = budget ∧ r ≤ x.span ∧ x.peak ≤ e ∧ x.risk ≤ d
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
def uniform (is' : List ℕ) (n p f : ℕ) : Row :=
  is'.foldr (fun i a => join (bin p i f (decide (i+1 = n))) a) ⟨0,0,0,0⟩
end Frontier
namespace Gap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
end Gap
namespace Balance

variable {A B J K : Type} [Finite A] [Inhabited A] [Inhabited B]
abbrev Word (A B : Type) := Sum (A × Bool) B
def bit : Word A B → Bool
  | .inl (_,b) => b
  | .inr _ => false
def wires {X : Type} (src : X → J → Bool) (dst : X → K → Bool) :=
  ∀ k, (∃ b, ∀ x, dst x k = b) ∨ ∃ j, ∀ x, dst x k = src x j
end Balance
namespace Codec

open Finset
abbrev Col := Bool × Bool × Bool × Bool
def col (f : Bool → Bool → Bool) : Col :=
  (f false false, f false true, f true false, f true true)
def x := col fun a _ => a
def y := col fun _ b => b
def high := col fun a b => a && b
def low := col fun a b => a && !b
def tail := col fun a b => !a && b
def base : Finset Col := {col (fun _ _ => false),col (fun _ _ => true)}
def raw := insert x (insert y base)
def canonical := insert high (insert low (insert tail base))
def gate (f : Bool → Bool → Bool) (a b : Col) : Col :=
  (f a.1 b.1, f a.2.1 b.2.1, f a.2.2.1 b.2.2.1, f a.2.2.2 b.2.2.2)
inductive Build : Finset Col → Finset Col → ℕ → Prop
| start (s) : Build s s 0
| add {s t k} (prev : Build s t k) {a b} (ha : a ∈ t) (hb : b ∈ t)
    (f : Bool → Bool → Bool) : Build s (insert (gate f a b) t) (k+1)
def Cost (s t : Finset Col) (n : ℕ) := ∃ u, Build s u n ∧ t ⊆ u
def altLow := col fun a b => !a && b
def altExtra := col fun a b => a && b
def alt := insert x (insert altLow (insert altExtra base))
end Codec
namespace Cone

abbrev Wires := Finset ℕ
inductive Expand : Wires → Wires → ℕ → Prop
| stop (s) : Expand s s 0
| gate {s t n} (w x y : ℕ) (live : w ∈ s)
    (rest : Expand (insert x (insert y (s.erase w))) t n) : Expand s t (n+1)
inductive Layers : Wires → Wires → ℕ → Prop
| stop (s) : Layers s s 0
| layer {s u t k d} (step : Expand s u k) (once : k ≤ s.card)
    (rest : Layers u t d) : Layers s t (d+1)
end Cone
namespace Synth

open Finset
variable {X : Type} [Fintype X]
abbrev Signal (X : Type) := (X → Bool) × ℕ
def extend (u v : Signal X) (g : Bool → Bool → Bool) : Signal X :=
  (fun x => g (u.1 x) (v.1 x), max u.2 v.2 + 1)
inductive Net (s : Finset (Signal X)) : ℕ → Finset (Signal X) → Prop
| inputs : Net s 0 s
| add {k t} (prev : Net s k t) {u v} (hu : u ∈ t) (hv : v ∈ t)
    (g : Bool → Bool → Bool) : Net s (k+1) (insert (extend u v g) t)
def successors (t : Finset (Signal X)) :=
  t.biUnion fun u => t.biUnion fun v =>
    (univ : Finset (Bool → Bool → Bool)).image fun g => insert (extend u v g) t
def reach (s : Finset (Signal X)) : ℕ → Finset (Finset (Signal X))
  | 0 => {s}
  | n+1 => let r := reach s n; r ∪ r.biUnion successors
def delivers (t : Finset (Signal X)) (outputs : Finset (X → Bool)) (d : ℕ) :=
  ∀ o ∈ outputs, ∃ w ∈ t, w.1 = o ∧ w.2 ≤ d
end Synth

open Frontier Balance Codec Synth in
def OpenProblem : Prop :=
  (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b E : K),
    0 < a → a ≤ b → ((∀ x : K, a ≤ x → x ≤ b → min (x-a) (b-x) ≤ E*x) ↔
      b-a ≤ E*(a+b))) ∧
  (∀ (ms : List (List Row)) (budget : ℕ) (r e d : ℚ),
    (∃ x ∈ dp ms, meets budget r e d x) ↔ ∃ y ∈ Frontier.all ms, meets budget r e d y) ∧
  (∀ (bits n p : ℕ) (r e d : ℚ),
    (∃ x ∈ dp (menus bits n p), meets (2^bits) r e d x) ↔
    ∃ y ∈ Frontier.all (menus bits n p), meets (2^bits) r e d y) ∧
  (∀ e f p : ℕ, uniform (List.range (2^e)) (2^e) p f ∈ Frontier.all (menus (e+f) (2^e) p) ∧
    (uniform (List.range (2^e)) (2^e) p f).labels = 2^(e+f)) ∧
  (∀ (X : Type) [Fintype X] (s : Finset (Signal X)) (outputs : Finset (X → Bool)) (n d : ℕ),
    (∃ t ∈ reach s n, delivers t outputs d) ↔
    ∃ k ≤ n, ∃ t, Net s k t ∧ delivers t outputs d) ∧
  (∀ (A B J K : Type) [Finite A] [Inhabited A] [Inhabited B]
    (payload : Word A B ≃ (J → Bool)) (canon : Word A B → K → Bool)
    (k : K), (∀ x, canon x k = bit x) →
    (∀ j, j ≠ k → ∀ a, canon (.inl (a,true)) j = canon (.inl (a,false)) j) →
    ¬ wires payload canon ∧ ¬ wires canon payload) ∧
  (∀ (s : Cone.Wires) (n d out : ℕ), Cone.Expand {out} s n → Cone.Layers {out} s d →
    s.card ≤ n+1 ∧ s.card ≤ 2^d) ∧
  ((Cost raw canonical 3 ∧ ∀ n, Cost raw canonical n → 3 ≤ n) ∧
    (Cost canonical raw 2 ∧ ∀ n, Cost canonical raw n → 2 ≤ n)) ∧
  ((Cost raw alt 2 ∧ ∀ n, Cost raw alt n → 2 ≤ n) ∧
    (Cost alt raw 1 ∧ ∀ n, Cost alt raw n → 1 ≤ n))
end Boundless.Curated.CS_A_ARCH_0048
namespace Boundless.Curated.CS_A_ARCH_0048
open Finset
namespace Frontier
theorem refl (a : Row) : Le a a := ⟨rfl,le_rfl,le_rfl,le_rfl⟩
theorem trans {a b c : Row} (h : Le a b) (g : Le b c) : Le a c :=
  ⟨h.1.trans g.1,g.2.1.trans h.2.1,h.2.2.1.trans g.2.2.1,h.2.2.2.trans g.2.2.2⟩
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
theorem sound (xs : List Row) : Covers (prune xs) xs := by
  induction xs with
  | nil => simp [Covers,prune]
  | cons a xs ih => exact step a _ _ ih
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
theorem fullCube (bits n p : ℕ) (r e d : ℚ) :
    (∃ x ∈ dp (menus bits n p), meets (2^bits) r e d x) ↔
    ∃ y ∈ all (menus bits n p), meets (2^bits) r e d y :=
  frontier _ _ _ _ _
theorem uniformMem (bits n p f : ℕ) (h : f ≤ bits) (is' : List ℕ) :
    uniform is' n p f ∈ all (is'.map fun i => (List.range (bits+1)).map fun j =>
      bin p i j (decide (i+1 = n))) := by
  induction is' with
  | nil => exact List.mem_cons_self
  | cons i is' ih =>
    exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨f,List.mem_range.mpr (by omega),rfl⟩,
      List.mem_map.mpr ⟨_,ih,rfl⟩⟩
theorem uniformCost (is' : List ℕ) (n p f : ℕ) :
    (uniform is' n p f).labels = is'.length * 2^f := by
  induction is' with
  | nil => simp [uniform]
  | cons i is' ih =>
    change 2^f + (uniform is' n p f).labels = _
    rw [ih,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm]
theorem fixed (e f p : ℕ) :
    uniform (List.range (2^e)) (2^e) p f ∈ all (menus (e+f) (2^e) p) ∧
    (uniform (List.range (2^e)) (2^e) p f).labels = 2^(e+f) := by
  refine ⟨uniformMem _ _ _ _ (by omega) _,?_⟩
  rw [uniformCost,List.length_range,pow_add]
end Frontier
namespace Gap
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem sharp (a b E : K) (ha : 0 < a) (hab : a ≤ b) :
    (∀ x : K, a ≤ x → x ≤ b → min (x-a) (b-x) ≤ E*x) ↔
    b-a ≤ E*(a+b) := by
  constructor
  · intro h
    have m := h ((a+b)/2) (by linarith) (by linarith)
    rw [min_eq_left (by linarith)] at m
    linarith
  · intro h x lo hi
    have ep : 0 ≤ E := by
      by_contra hh
      have hn := lt_of_not_ge hh
      have := mul_neg_of_neg_of_pos hn (show 0 < a+b by linarith)
      linarith
    rcases le_total (2*x) (a+b) with l|l
    · apply le_trans (min_le_left _ _)
      rcases le_total E 1 with g|g
      · nlinarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr l)]
      · nlinarith [mul_le_mul_of_nonneg_right g (show 0 ≤ x by linarith)]
    · apply le_trans (min_le_right _ _)
      nlinarith [mul_le_mul_of_nonneg_left l ep]
end Gap
namespace Balance
variable {A B J K : Type} [Finite A] [Inhabited A] [Inhabited B]
omit [Inhabited A] in
theorem unbalanced (f : Word A B → Word A B) (onto : Function.Surjective f)
    (flip : ∀ x, bit (f x) = !(bit x)) : False := by
  have pre (b : B) : ∃ a : A, f (.inl (a,true)) = .inr b := by
    obtain ⟨x,e⟩ := onto (.inr b)
    have h := flip x
    rw [e] at h
    cases x with
    | inr => simp [bit] at h
    | inl p =>
      cases p with
      | mk a v =>
        cases v
        · simp [bit] at h
        · exact ⟨a,e⟩
  have other (a : A) : ∃ c : A, f (.inl (c,true)) = .inl (a,false) := by
    obtain ⟨x,e⟩ := onto (.inl (a,false))
    have h := flip x
    rw [e] at h
    cases x with
    | inr => simp [bit] at h
    | inl p =>
      cases p with
      | mk c v =>
        cases v
        · simp [bit] at h
        · exact ⟨c,e⟩
  classical
  let g := fun a => (other a).choose
  have spec (a) : f (.inl (g a,true)) = .inl (a,false) := (other a).choose_spec
  have inj : Function.Injective g := by
    intro a c eq
    have h := spec a
    rw [eq,spec] at h
    simpa using h.symm
  obtain ⟨a,e⟩ := pre default
  obtain ⟨c,h⟩ := Finite.surjective_of_injective inj a
  rw [← h,spec] at e
  contradiction
theorem strict (raw : Word A B ≃ (J → Bool)) (canon : Word A B → K → Bool)
    (k : K) (last : ∀ x, canon x k = bit x)
    (same : ∀ j, j ≠ k → ∀ a, canon (.inl (a,true)) j = canon (.inl (a,false)) j) :
    ¬ wires raw canon ∧ ¬ wires canon raw := by
  have diff (j : J) (h : ∀ x, raw x j = bit x) : False := by
    let f := fun x => raw.symm (fun i => !(raw x i))
    have inv (x) : f (f x) = x := by simp [f]
    apply unbalanced f (fun x => ⟨f x,inv x⟩)
    intro x
    rw [← h, ← h]
    simp [f]
  constructor
  · intro w
    rcases w k with ⟨b,e⟩ | ⟨j,e⟩
    · have h := e (.inl (default,true))
      have g := e (.inl (default,false))
      rw [last] at h g
      simp [bit] at h g
      simp_all
    · exact diff j fun x => (e x).symm.trans (last x)
  · intro w
    have eq : raw (.inl (default,true)) = raw (.inl (default,false)) := by
      funext j
      rcases w j with ⟨b,e⟩ | ⟨i,e⟩
      · rw [e,e]
      · by_cases hi : i = k
        · subst i
          exact (diff j fun x => (e x).trans (last x)).elim
        · rw [e,e,same i hi]
    simpa using raw.injective eq
end Balance
namespace Codec
open Finset
theorem lower {s t n} (h : Cost s t n) : (t \ s).card ≤ n := by
  obtain ⟨u,b,e⟩ := h
  have aux : (u \ s).card ≤ n := by
    clear e
    induction b with
    | start => simp
    | @add u k prev a b ha hb f ih =>
      have sub : insert (gate f a b) u \ s ⊆ insert (gate f a b) (u \ s) := by
        intro i h
        simp only [mem_sdiff,mem_insert] at *
        rcases h with ⟨rfl|hi,hn⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hi,hn⟩
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ih 1))
  exact (card_le_card (show t \ s ⊆ u \ s from fun _ h =>
    mem_sdiff.mpr ⟨e (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)).trans aux
theorem sharp :
    (Cost raw canonical 3 ∧ ∀ n, Cost raw canonical n → 3 ≤ n) ∧
    (Cost canonical raw 2 ∧ ∀ n, Cost canonical raw n → 2 ≤ n) := by
  have d1 := Build.add (Build.start raw) (a:=x) (b:=y) (by decide) (by decide) (fun a b => a && b)
  have d2 := Build.add d1 (a:=x) (b:=y) (by decide) (by decide) (fun a b => a && !b)
  have d3 := Build.add d2 (a:=x) (b:=y) (by decide) (by decide) (fun a b => !a && b)
  have e1 := Build.add (Build.start canonical) (a:=high) (b:=low) (by decide) (by decide) (fun a b => a || b)
  have e2 := Build.add e1 (a:=high) (b:=tail) (by decide) (by decide) (fun a b => a || b)
  exact ⟨⟨⟨_,d3,by decide⟩,fun _ h => (show 3 ≤ (canonical \ raw).card by decide).trans (lower h)⟩,
    ⟨⟨_,e2,by decide⟩,fun _ h => (show 2 ≤ (raw \ canonical).card by decide).trans (lower h)⟩⟩
-- Short prefix 1 has exponent 2. Prefixes 00,01 have exponents 0,1.
theorem reordered :
    (Cost raw alt 2 ∧ ∀ n, Cost raw alt n → 2 ≤ n) ∧
    (Cost alt raw 1 ∧ ∀ n, Cost alt raw n → 1 ≤ n) := by
  have d1 := Build.add (Build.start raw) (a:=x) (b:=y) (by decide) (by decide) (fun a b => !a && b)
  have d2 := Build.add d1 (a:=x) (b:=y) (by decide) (by decide) (fun a b => a && b)
  have e := Build.add (Build.start alt) (a:=altLow) (b:=altExtra) (by decide) (by decide) (fun a b => a || b)
  exact ⟨⟨⟨_,d2,by decide⟩,fun _ h => (show 2 ≤ (alt \ raw).card by decide).trans (lower h)⟩,
    ⟨⟨_,e,by decide⟩,fun _ h => (show 1 ≤ (raw \ alt).card by decide).trans (lower h)⟩⟩
end Codec
namespace Cone
theorem size {s t n} (h : Expand s t n) : t.card ≤ s.card + n := by
  induction h with
  | stop => omega
  | @gate s t n w x y live _ ih =>
    have a := card_insert_le x (insert y (s.erase w))
    have b := card_insert_le y (s.erase w)
    have c := card_erase_add_one live
    omega
theorem depth {s t d} (h : Layers s t d) : t.card ≤ s.card * 2^d := by
  induction h with
  | stop => simp
  | @layer s u t k d step once _ ih =>
    have a := size step
    have b : u.card ≤ s.card*2 := by omega
    exact ih.trans ((Nat.mul_le_mul_right (2^d) b).trans_eq (by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]))
theorem bounds {s n d} (out : ℕ) (a : Expand {out} s n) (b : Layers {out} s d) :
    s.card ≤ n+1 ∧ s.card ≤ 2^d := by
  simpa [Nat.add_comm] using And.intro (size a) (depth b)
end Cone
namespace Synth
open Finset
variable {X : Type} [Fintype X]
theorem exactReach (s t : Finset (Signal X)) (n : ℕ) :
    t ∈ reach s n ↔ ∃ k ≤ n, Net s k t := by
  induction n generalizing t with
  | zero =>
    simp only [reach,mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0,le_rfl,.inputs⟩
    · rintro ⟨k,h,b⟩
      have hk : k = 0 := by omega
      subst k
      cases b
      rfl
  | succ n ih =>
    simp only [reach,mem_union,mem_biUnion,successors,mem_image,mem_univ,true_and]
    constructor
    · rintro (old|⟨w,hw,u,hu,v,hv,g,rfl⟩)
      · obtain ⟨k,h,b⟩ := (ih t).mp old
        exact ⟨k,by omega,b⟩
      · obtain ⟨k,h,b⟩ := (ih w).mp hw
        exact ⟨k+1,by omega,.add b hu hv g⟩
    · rintro ⟨k,h,b⟩
      by_cases e : k ≤ n
      · exact Or.inl ((ih t).mpr ⟨k,e,b⟩)
      right
      cases b with
      | inputs => omega
      | add prev hu hv g => exact ⟨_,(ih _).mpr ⟨_,by omega,prev⟩,_,hu,_,hv,g,rfl⟩
theorem exactCost (s : Finset (Signal X)) (outputs : Finset (X → Bool)) (n d : ℕ) :
    (∃ t ∈ reach s n, delivers t outputs d) ↔
    ∃ k ≤ n, ∃ t, Net s k t ∧ delivers t outputs d := by
  constructor
  · rintro ⟨t,h,o⟩
    obtain ⟨k,l,b⟩ := (exactReach s t n).mp h
    exact ⟨k,l,t,b,o⟩
  · rintro ⟨k,l,t,b,o⟩
    exact ⟨t,(exactReach s t n).mpr ⟨k,l,b⟩,o⟩
end Synth

theorem combined : OpenProblem :=
  ⟨fun _ _ _ _ => Gap.sharp, Frontier.frontier, Frontier.fullCube, Frontier.fixed,
   fun _ _ => Synth.exactCost, fun _ _ _ _ _ _ _ => Balance.strict,
   fun _ _ _ => Cone.bounds, Codec.sharp, Codec.reordered⟩
end Boundless.Curated.CS_A_ARCH_0048
#print axioms Boundless.Curated.CS_A_ARCH_0048.combined
