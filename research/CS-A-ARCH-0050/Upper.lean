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
#print axioms Boundless.Curated.CS_A_ARCH_0050.Packed32.upper
