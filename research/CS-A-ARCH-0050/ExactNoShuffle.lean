import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
/- Bin Huang (@benny108), assisted by OpenAI Codex. OP-AR1717. -/
import Mathlib.Analysis.Real.Sqrt
namespace Boundless.Curated.CS_A_ARCH_0050
namespace Progressive
open Finset
noncomputable section
variable {ι : Type} [Fintype ι]

def mass (w y : ι → ℝ) := ∑ i, w i * (y i)^2
def cross (w x y : ι → ℝ) := ∑ i, w i * x i * y i
def loss (w x y : ι → ℝ) (a : ℝ) := ∑ i, w i * (x i - a*y i)^2

abbrev Label (k d : ℕ) := Fin k × Fin d

variable {k d : ℕ}
def allowed (balanced : Bool) (f : Label k d → Fin k) :=
  balanced = true → ∃ e : Equiv.Perm (Label k d), ∀ i, f i = (e i).1

def tables (balanced : Bool) (k d : ℕ) :
    Finset (Label k d → Label k d) := by
  classical
  exact univ.filter fun y => ∃ f : Label k d → Fin k, allowed balanced f ∧
    ∃ g : Fin k → Label k d, y = g ∘ f

def gain (w x y : ι → ℝ) :=
  if 0 < cross w x y then (cross w x y)^2 / mass w y else 0

def optimum (w x : Label k d → ℝ) (balanced : Bool) (v : ℝ) :=
  (∃ y ∈ tables balanced k d, ∃ a : ℝ, 0 < a ∧
    loss w x (x ∘ y) a / mass w x = v) ∧
  ∀ y ∈ tables balanced k d, ∀ a : ℝ, 0 < a →
    v ≤ loss w x (x ∘ y) a / mass w x

def Gap : Prop :=
  ∀ (k d : ℕ) (w x : Label k d → ℝ), (∀ i, 0 ≤ w i) →
    0 < mass w x → (∃ i, x i = 0) →
    ∃ h : ∀ t : Bool, (tables t k d).Nonempty,
    let G := fun t => (tables t k d).sup' (h t) (fun y => gain w x (x ∘ y))
    (∀ t, optimum w x t ((mass w x - G t) / mass w x)) ∧
    0 ≤ (G false - G true) / mass w x ∧
    ((G false - G true) / mass w x = 0 ↔
      ∃ y ∈ tables true k d, gain w x (x ∘ y) = G false)
end
end Progressive

namespace Nibble
noncomputable section
def loss (y : ℕ → ℝ) : ℝ :=
  512*((0) - y 0)^2 +
  384*((1) - y 1)^2 +
  288*((2) - y 2)^2 +
  192*((3) - y 3)^2 +
  128*((4) - y 4)^2 +
  64*((6) - y 5)^2 +
  32*((8) - y 6)^2 +
  1*((12) - y 7)^2 +
  512*((0) - y 8)^2 +
  384*((-1) - y 9)^2 +
  288*((-2) - y 10)^2 +
  192*((-3) - y 11)^2 +
  128*((-4) - y 12)^2 +
  64*((-6) - y 13)^2 +
  32*((-8) - y 14)^2 +
  1*((-12) - y 15)^2

def native (x : ℝ) := x ∈ ([0,1,2,3,4,6,8,12,-1,-2,-3,-4,-6,-8,-12] : List ℝ)

def Strict : Prop :=
  ∃ enc dec : ℕ → ℕ, ∃ u v : ℕ → ℝ,
    (∀ i : Fin 16, enc i.val < 16 ∧ dec i.val < 16 ∧
      dec (enc i.val) = i.val ∧ enc (dec i.val) = i.val) ∧
    (∀ i : Fin 4, native (u i.val)) ∧ (∀ i : Fin 8, native (v i.val)) ∧
    (∀ r : ℕ → ℝ, loss (fun i => (2/3)*u (enc i / 4)) < loss (fun i => r (i / 4))) ∧
    (∀ r : ℕ → ℝ, loss (fun i => (1/2)*v (enc i / 2)) < loss (fun i => r (i / 2)))
end
end Nibble
namespace SpillFree
open Finset
variable {S I : Type}
variable (step : S → I → S) (start : S) (ok : S → Prop)

def lower (k : ℕ) := ∃ p : S → ℕ, p start = 0 ∧
  (∀ s i, p (step s i) ≤ p s + 1) ∧ ∀ s, ok s → k ≤ p s

def hit (k : ℕ) := ∃ code : List I, code.length = k ∧ ok (code.foldl step start)
end SpillFree

namespace Packed32
open SpillFree
abbrev Word := Fin 32 → Bool
abbrev Reg (r : ℕ) := Fin r → Word
abbrev Source (r : ℕ) := Fin r ⊕ Word
abbrev Op (r : ℕ) :=
  (Source r × Source r × Source r × (Bool → Bool → Bool → Bool)) ⊕
  (Fin r × Bool × Fin 32) ⊕ (Fin r × Fin r × (Fin 4 → Fin 8))
abbrev Cmd (r : ℕ) := Fin r × Op r
variable {r : ℕ} {X : Type}

def read (v : Reg r) : Source r → Word
  | .inl i => v i
  | .inr c => c

def eval (v : Reg r) : Op r → Word
  | .inl (a,b,c,f) => fun i => f (read v a i) (read v b i) (read v c i)
  | .inr (.inl (a,left,k)) => fun i =>
    if left then
      if k.val ≤ i.val then v a ⟨i.val-k.val,by omega⟩ else false
    else if h : i.val+k.val < 32 then v a ⟨i.val+k.val,h⟩ else false
  | .inr (.inr (a,b,sel)) => fun i =>
    let j := sel ⟨i.val/8,by omega⟩
    v (if j.val < 4 then a else b) ⟨8*(j.val%4)+i.val%8,by omega⟩

def run (v : X → Reg r) (c : Cmd r) : X → Reg r :=
  fun x i => if i = c.1 then eval (v x) c.2 else v x i

def goal (target : X → Word) (v : X → Reg r) := ∃ i, ∀ x, v x i = target x

def quiet (v : Bool → Reg r) := ∀ a i, i ≠ 0 → v false a i = v true a i
def nativeTest (b : Bool) : Word := fun i =>
  (if b then (14 : ℕ) else 11).testBit i.val

def Exact : Prop :=
  (∀ (r : ℕ) (X : Type) [Fintype X] [DecidableEq X] (v : X → Reg r) (target : X → Word),
    (∀ k j, lower run v (goal target) k → hit run v (goal target) j → k ≤ j) ∧
    ((∃ k < Fintype.card (X → Reg r), hit run v (goal target) k ∧ lower run v (goal target) k) ∨
    (∃ U : Finset (X → Reg r), v ∈ U ∧ (∀ s ∈ U, ∀ i, run s i ∈ U) ∧
      ∀ s ∈ U, ¬ goal target s))
  ) ∧
  ∀ (r j : ℕ) (v : Bool → Reg r), quiet v → ∀ y : Bool → Word,
    (∀ b (i : Fin 32), i.val < 4 → y b i = nativeTest b i) →
    hit run v (goal y) j → 2 ≤ j
end Packed32

def OpenProblem : Prop := Progressive.Gap ∧ Nibble.Strict ∧ Packed32.Exact
end Boundless.Curated.CS_A_ARCH_0050
/- OP-AR1717. Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0050.Packed32
open SpillFree

def shift (left : Bool) (k : Fin 32) : Cmd 2 := (1,.inr (.inl (0,left,k)))
def table (mask : ℕ) (op : Bool → Bool → Bool → Bool) : Cmd 2 :=
  (0,.inl (.inl 0,.inl 1,.inr (fun i => mask.testBit i.val),op))
def spread (mask : ℕ) := table mask fun a b c => (a || b) && c
def nine : List (Cmd 2) :=
  [(0,.inr (.inr (0,0,fun i => if i = 0 then 0 else if i = 2 then 1 else 2))),
    shift true 4, spread 0x0f0f0f0f,
    shift true 2, spread 0x33333333,
    shift true 2, table 0 (fun a b _ => a || b),
    shift false 1, table 0x11111111 (fun a b c => if c then !(a && b) else a)]

def loaded (x : Word) : Reg 2 := fun a i =>
  if a = 0 ∧ i.val < 16 then x i else false

def decoded (x : Word) : Word := fun i =>
  let a := x ⟨2*(i.val/4),by omega⟩
  let b := x ⟨2*(i.val/4)+1,by omega⟩
  match i.val % 4 with
  | 0 => !(a && b)
  | 1 => b
  | 2 => a
  | _ => b

set_option maxHeartbeats 4000000 in
theorem upper : hit run loaded (goal decoded) 9 := by
  refine ⟨nine,rfl,0,?_⟩
  intro x
  funext i
  fin_cases i <;> simp [nine,shift,spread,table,run,eval,read,loaded,decoded,Nat.testBit]
end Boundless.Curated.CS_A_ARCH_0050.Packed32
namespace Boundless.Curated.CS_A_ARCH_0050.Packed32
open Finset SpillFree
variable {r : ℕ}
abbrev State (r : ℕ) := Word → Reg r

def support (m : ℤ) (v : Word → Word) (D : Finset ℤ) :=
  ∀ (x y : Word) (i j : Fin 32), (∀ k, k ≠ i → x k = y k) →
    v x j ≠ v y j → ((j.val:ℤ)-i.val)%m ∈ D

def fromReg (v : State r) (a : Fin r) := fun x => v x a

def carry (m : ℤ) (v : State r) (D : Finset ℤ) (b : ℕ) :=
  ∀ a, ∃ E : Finset ℤ, E ⊆ D ∧ E.card ≤ b ∧ support m (fromReg v a) E

theorem sourceSupport {m : ℤ} {v : State r} {D : Finset ℤ} {b : ℕ}
    (h : carry m v D b) (s : Source r) :
    ∃ E : Finset ℤ, E ⊆ D ∧ E.card ≤ b ∧ support m (fun x => read (v x) s) E := by
  cases s with
  | inl a => exact h a
  | inr a => exact ⟨∅,empty_subset _,by simp,fun _ _ _ _ _ ne => (ne rfl).elim⟩

def branch : Op r → ℕ
  | .inl _ => 3
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem opStep {m : ℤ} {v : State 2} {D : Finset ℤ} {b : ℕ}
    (h : carry m v D b) (o : Op 2) (hm : branch o = 2 → m = 8) :
    ∃ D' E : Finset ℤ, D ⊆ D' ∧ D'.card ≤ (if branch o = 1 then 2 else 1)*D.card ∧
      E ⊆ D' ∧ E.card ≤ (if branch o = 1 then 1 else 2)*b ∧ support m (fun x => eval (v x) o) E := by
  rcases o with ⟨a,c,d,f⟩|⟨a,l,k⟩|⟨a,c,sel⟩
  · obtain ⟨A,sa,ca,ha⟩ := h 0
    obtain ⟨C,sc,cc,hc⟩ := h 1
    refine ⟨D,A ∪ C,Subset.rfl,by simp [branch],union_subset sa sc,?_,?_⟩
    · simp only [branch,show (3:ℕ) ≠ 1 by decide,ite_false]
      have := card_union_le A C
      omega
    intro x y i j t u
    simp only [mem_union]
    by_contra! bad
    have eq (s : Source 2) : read (v x) s j = read (v y) s j := by
      rcases s with k|k
      · fin_cases k
        · exact Classical.byContradiction fun z => bad.1 (ha x y i j t z)
        · exact Classical.byContradiction fun z => bad.2 (hc x y i j t z)
      · rfl
    apply u
    simp only [eval,eq]
  · obtain ⟨A,sa,ca,ha⟩ := h a
    let g := fun z : ℤ => (z + if l then (k.val:ℤ) else -(k.val:ℤ)) % m
    refine ⟨D ∪ D.image g,A.image g,subset_union_left,?_,?_,?_,?_⟩
    · simp only [branch,ite_true]
      have := card_union_le D (D.image g)
      have : (D.image g).card ≤ D.card := card_image_le
      omega
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_union_right _ (mem_image_of_mem g (sa hi))
    · simpa [branch] using (card_image_le (s:=A) (f:=g)).trans ca
    intro x y i j t u
    suffices ∃ p : Fin 32, v x a p ≠ v y a p ∧
        (p.val:ℤ) + (if l then (k.val:ℤ) else -(k.val:ℤ)) = j.val by
      obtain ⟨p,e,z⟩ := this
      refine mem_image.mpr ⟨_,ha x y i p t e,?_⟩
      unfold g
      rw [Int.emod_add_emod,show (p.val:ℤ)-i.val + (if l then (k.val:ℤ) else -(k.val:ℤ)) =
        j.val-i.val by omega]
    simp only [eval] at u
    split at u
    · split at u
      · exact ⟨_,u,by simp_all⟩
      · exact (u rfl).elim
    · split at u
      · exact ⟨_,u,by simp_all⟩
      · exact (u rfl).elim
  · obtain ⟨A,sa,ca,ha⟩ := h a
    obtain ⟨C,sc,cc,hc⟩ := h c
    have eq := hm rfl
    subst m
    refine ⟨D,A ∪ C,Subset.rfl,by simp [branch],union_subset sa sc,?_,?_⟩
    · simp only [branch,show (2:ℕ) ≠ 1 by decide,ite_false]
      have := card_union_le A C
      omega
    intro x y i j t u
    let z := sel ⟨j.val/8,by omega⟩
    let p : Fin 32 := ⟨8*(z.val%4)+j.val%8,by omega⟩
    have eq : ((j.val:ℤ)-i.val)%8 = ((p.val:ℤ)-i.val)%8 := by unfold p; simp;omega
    rw [eq]
    change v x (if z.val < 4 then a else c) p ≠ v y (if z.val < 4 then a else c) p at u
    split at u
    · exact mem_union_left _ (ha x y i p t u)
    · exact mem_union_right _ (hc x y i p t u)
def count (n : ℕ) (l : List (Cmd r)) := (l.filter fun c => branch c.2 = n).length

theorem sizes (l : List (Cmd r)) :
    count 1 l + count 2 l + count 3 l = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have pos : branch c.2 = 1 ∨ branch c.2 = 2 ∨ branch c.2 = 3 := by
      rcases c with ⟨d,o|o|o⟩ <;> simp [branch]
    unfold count at *
    rcases pos with k|k|k <;> simp [k] <;> omega

theorem chain (l : List (Cmd 2)) {v : State 2} {m : ℤ} {D : Finset ℤ} {b : ℕ}
    (h : carry m v D b) (hm : count 2 l > 0 → m = 8) :
    ∃ A : Finset ℤ, A.card ≤ 2^(count 1 l)*D.card ∧
      carry m (l.foldl run v) A (2^(count 2 l)*2^(count 3 l)*b) := by
  induction l generalizing v D b with
  | nil => exact ⟨D,by simp [count],by simpa [count] using h⟩
  | cons c l ih =>
    have pos : branch c.2 = 1 ∨ branch c.2 = 2 ∨ branch c.2 = 3 := by
      rcases c with ⟨d,o|o|o⟩ <;> simp [branch]
    have tail : count 2 l > 0 → m = 8 := by
      intro t
      apply hm
      unfold count at *
      simp only [List.filter_cons]
      split <;> simp_all
    obtain ⟨F,E,s,g,u,e,t⟩ := opStep h c.2 (fun z => hm (by simp [count,z]))
    have next : carry m (run v c) F ((if branch c.2 = 1 then 1 else 2)*b) := by
      intro a
      by_cases z : a = c.1
      · refine ⟨E,u,e,?_⟩
        rw [show fromReg (run v c) a = (fun x => eval (v x) c.2) by funext x; simp [fromReg,run,z]]; exact t
      obtain ⟨B,p,q,w⟩ := h a
      refine ⟨B,p.trans s,?_,?_⟩
      · rcases pos with k|k|k <;> simp [k] <;> omega
      · rw [show fromReg (run v c) a = fromReg v a by funext x; simp [fromReg,run,z]]; exact w
    obtain ⟨A,x,y⟩ := ih next tail
    refine ⟨A,x.trans ((Nat.mul_le_mul_left _ g).trans ?_),?_⟩
    · rcases pos with k|k|k <;> simp [count,k,pow_succ,mul_assoc]
    · rw [List.foldl_cons]
      convert y using 1
      rcases pos with k|k|k <;> simp [count,k,pow_succ] <;> ring


theorem needed {m : ℤ} {E : Finset ℤ} (h : support m decoded E) :
    ∀ n ∈ range 17, (if n = 0 then -1 else if n = 16 then 16 else (n:ℤ)-1)%m ∈ E := by
  have w (i j : Fin 32)
      (d : decoded (fun _ => true) j ≠ decoded (fun k => decide (k ≠ i)) j) :
      ((j.val:ℤ)-i.val)%m ∈ E := by
    exact h _ _ i j (by intro k t; simp [t]) d
  intro n hn
  have lt := mem_range.mp hn
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact w 1 0 (by decide)
  · exact w 1 1 (by decide)
  · exact w 3 4 (by decide)
  · exact w 3 5 (by decide)
  · exact w 5 8 (by decide)
  · exact w 5 9 (by decide)
  · exact w 7 12 (by decide)
  · exact w 7 13 (by decide)
  · exact w 9 16 (by decide)
  · exact w 9 17 (by decide)
  · exact w 11 20 (by decide)
  · exact w 11 21 (by decide)
  · exact w 13 24 (by decide)
  · exact w 13 25 (by decide)
  · exact w 15 28 (by decide)
  · exact w 15 29 (by decide)
  · exact w 14 30 (by decide)
theorem bounds (l : List (Cmd 2)) (ok : goal decoded (l.foldl run loaded))
    (m : ℤ) (hm : count 2 l > 0 → m = 8) :
    ∃ E : Finset ℤ, (∀ n ∈ range 17, (if n = 0 then -1 else if n = 16 then 16 else (n:ℤ)-1)%m ∈ E) ∧ E.card ≤ 2^count 1 l ∧
      E.card ≤ 2^count 2 l * 2^count 3 l := by
  have init : carry m loaded {0} 1 := by
    intro a
    refine ⟨{0},Subset.rfl,by simp,?_⟩
    intro x y i j d e
    have z : j = i := Classical.byContradiction fun t => e (by simp [fromReg,loaded,d j t])
    simp [z]
  obtain ⟨D,g,p⟩ := chain l init hm
  obtain ⟨a,u⟩ := ok
  obtain ⟨E,s,t,h⟩ := p a
  rw [show fromReg (l.foldl run loaded) a = decoded from funext u] at h
  exact ⟨E,needed h,(card_le_card s).trans (by simpa using g),by simpa using t⟩


theorem noShuffle (l : List (Cmd 2)) (np : count 2 l = 0)
    (ok : goal decoded (l.foldl run loaded)) : 10 ≤ l.length := by
  obtain ⟨E,q,g,t⟩ := bounds l ok 0 (by omega)
  let f := fun n : ℕ => if n = 0 then (-1:ℤ) else if n = 16 then 16 else (n:ℤ)-1
  have inj : Set.InjOn f ↑(range 17) := by
    intro i hi j hj e
    simp only [mem_coe,mem_range] at hi hj
    unfold f at e
    split_ifs at e <;> omega
  have sub : (range 17).image f ⊆ E := by
    intro x hx
    obtain ⟨i,u,rfl⟩ := mem_image.mp hx
    simpa [f] using q i u
  have big := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at big
  have five (n : ℕ) (hn : 17 ≤ 2^n) : 5 ≤ n := by
    by_contra! low
    have q : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases q with e|e|e|e|e <;> rw [e] at hn <;> norm_num at hn
  rw [np,pow_zero,one_mul] at t
  have := five _ (big.trans g)
  have := five _ (big.trans t)
  have := sizes l
  omega

def ten : List (Cmd 2) := [shift true 8,spread 0x00ff00ff] ++ nine.tail

set_option maxHeartbeats 4000000 in
theorem optimalNoShuffle : ∃ l : List (Cmd 2), count 2 l = 0 ∧ l.length = 10 ∧
    goal decoded (l.foldl run loaded) ∧
    ∀ v : List (Cmd 2), count 2 v = 0 → goal decoded (v.foldl run loaded) → l.length ≤ v.length := by
  refine ⟨ten,by decide,rfl,⟨0,?_⟩,noShuffle⟩
  intro x
  funext i
  fin_cases i <;> simp [ten,nine,shift,spread,table,run,eval,read,loaded,decoded,Nat.testBit]

end Boundless.Curated.CS_A_ARCH_0050.Packed32
#print axioms Boundless.Curated.CS_A_ARCH_0050.Packed32.optimalNoShuffle
