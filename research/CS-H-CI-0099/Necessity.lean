import Init

/-!
CS-H-CI-0099 (LLM-1). Noisy paired diagnostics for causal question answering.
Bin Huang (@benny108), assisted by OpenAI Codex. Model and sources in README.md.
-/
namespace Boundless.Curated.CS_H_CI_0099

inductive Skill where
  | knowledge | reasoning | prior
  deriving DecidableEq
open Skill

structure State where
  k : Bool
  r : Bool
  p : Bool
  deriving DecidableEq

def read (s : State) : Skill → Bool
  | knowledge => s.k
  | reasoning => s.r
  | prior => s.p

def setBit (s : State) (c : Skill) (v : Bool) : State :=
  match c with
  | knowledge => {s with k := v}
  | reasoning => {s with r := v}
  | prior => {s with p := v}

def sum8 (f : State → Rat) :=
  f ⟨false,false,false⟩ + f ⟨false,false,true⟩ +
  f ⟨false,true,false⟩ + f ⟨false,true,true⟩ +
  f ⟨true,false,false⟩ + f ⟨true,false,true⟩ +
  f ⟨true,true,false⟩ + f ⟨true,true,true⟩

def unit (x : Rat) := 0 ≤ x ∧ x ≤ 1
def close (d x y : Rat) := x-y ≤ d ∧ y-x ≤ d

/-- A common latent state on a causal QA trial. The two probes for each
skill can have different unknown false-positive and true-positive rates. -/
structure Model where
  mass : State → Rat
  probe : Skill → Bool → Bool → Rat
  correct : State → Rat

def valid (a g : Rat) (m : Model) :=
  sum8 m.mass = 1 ∧ (∀ s, a ≤ m.mass s) ∧ (∀ s, unit (m.correct s)) ∧
  (∀ c j v, unit (m.probe c j v)) ∧
  ∀ c j, m.probe c j false + g ≤ m.probe c j true

/-- None omits a binary readout. Some t uses the observed bit minus t. -/
abbrev Test := Skill → Bool → Option Rat
def allowed (T : Test) :=
  ∀ c j t, T c j = some t → unit t
def factor (x : Rat) : Option Rat → Rat
  | none => 1
  | some t => x-t

def pair (m : Model) (s : State) (T : Test) (c : Skill) :=
  factor (m.probe c false (read s c)) (T c false) *
  factor (m.probe c true (read s c)) (T c true)

/-- Mixed moments of the six observable probes, with or without the
correctness indicator. Conditional independence gives this product. -/
def moment (m : Model) (T : Test) (withAnswer : Bool) :=
  sum8 fun s => m.mass s * pair m s T knowledge * pair m s T reasoning *
    pair m s T prior * (if withAnswer then m.correct s else 1)

def agree (d : Rat) (m l : Model) :=
  ∀ T, allowed T → ∀ b, close d (moment m T b) (moment l T b)

def contribution (m : Model) (c : Skill) (s : State) :=
  m.correct (setBit s c true) - m.correct (setBit s c false)

/-- Stability of the full response surface and all twelve conditional
contributions, and necessity of the second probe for each named skill. -/
def OpenProblem : Prop :=
  (∀ (a g d : Rat), unit a → 0<a → unit g → 0<g → 0≤d →
    ∀ m l, valid a g m → valid a g l → agree d m l →
      (∀ s, close (16*d/(a^4*g^6)) (m.correct s) (l.correct s)) ∧
      (∀ c s, close (32*d/(a^4*g^6)) (contribution m c s) (contribution l c s))) ∧
  (∀ c : Skill, ∃ m l : Model, valid (1/8) (1/2) m ∧ valid (1/8) (1/2) l ∧
    (∀ T, allowed T → T c true = none → ∀ b, moment m T b = moment l T b) ∧
    ∀ s, contribution m c s = 1 ∧ contribution l c s = 1/2)

end Boundless.Curated.CS_H_CI_0099

namespace Boundless.Curated.CS_H_CI_0099
open Skill
def noisy (v : Bool) : Rat := if v then 3/4 else 1/4
def exactBit (v : Bool) : Rat := if v then 1 else 0
def firstWorld (c : Skill) : Model where
  mass _ := 1/8
  probe _ _ := noisy
  correct s := exactBit (read s c)
def secondWorld (c : Skill) : Model where
  mass _ := 1/8
  probe i j := if i=c ∧ j=false then exactBit else noisy
  correct s := noisy (read s c)

theorem legalPair (c : Skill) :
    valid (1/8) (1/2) (firstWorld c) ∧ valid (1/8) (1/2) (secondWorld c) := by
  have h (v : Bool) : unit (noisy v) ∧ unit (exactBit v) := by
    cases v <;> unfold unit <;> decide +kernel
  have a : noisy false+1/2≤noisy true := by decide +kernel
  have b : exactBit false+1/2≤exactBit true := by decide +kernel
  constructor
  · exact ⟨by simp only [sum8,firstWorld]; decide +kernel,fun _ => Rat.le_refl,
      fun _ => (h _).2,fun _ _ _ => (h _).1,fun _ _ => a⟩
  · refine ⟨?_,fun _ => Rat.le_refl,fun _ => (h _).1,?_,?_⟩
    · simp only [secondWorld,sum8]; decide +kernel
    · intro i j v
      simp only [secondWorld]
      split <;> exact (by have := h v; grind)
    · intro i j
      simp only [secondWorld]
      split <;> assumption

theorem singleMatch (c : Skill) (T : Test) (miss : T c true=none) (b : Bool) :
    moment (firstWorld c) T b = moment (secondWorld c) T b := by
  cases h : T c false <;> cases c <;> cases b <;>
    simp [moment,sum8,pair,firstWorld,secondWorld,read,miss,h,factor,noisy,exactBit] <;> grind

theorem necessity (c : Skill) : ∃ m l : Model, valid (1/8) (1/2) m ∧ valid (1/8) (1/2) l ∧
    (∀ T, allowed T → T c true = none → ∀ b, moment m T b = moment l T b) ∧
    ∀ s, contribution m c s = 1 ∧ contribution l c s = 1/2 := by
  refine ⟨firstWorld c,secondWorld c,(legalPair c).1,(legalPair c).2,
    fun T _ h b => singleMatch c T h b,?_⟩
  intro s
  cases c <;> simp [contribution,firstWorld,secondWorld,setBit,read,noisy,exactBit] <;> decide +kernel
end Boundless.Curated.CS_H_CI_0099
#print axioms Boundless.Curated.CS_H_CI_0099.necessity

namespace Boundless.Curated.CS_H_CI_0099
open Skill

def isolate (m l : Model) (s : State) : Test :=
  fun c j => some ((if j then l else m).probe c j (!(read s c)))

theorem admissible {a g : Rat} {m l : Model} (hm : valid a g m) (hl : valid a g l)
    (s : State) : allowed (isolate m l s) := by
  intro c j t h
  unfold isolate at h
  cases j <;> simp at h <;> subst t
  · exact hm.2.2.2.1 _ _ _
  · exact hl.2.2.2.1 _ _ _

theorem uniqueSum (F : State → Rat) (s : State) (h : ∀ t, t≠s → F t=0) :
    sum8 F=F s := by
  have e : F = fun t => if t=s then F s else 0 := by
    funext t
    split
    · grind
    · exact h t (by assumption)
  conv => lhs; rw [e]
  obtain ⟨x,y,z⟩ := s
  cases x <;> cases y <;> cases z <;> simp [sum8,Rat.add_zero,Rat.zero_add]

def load (m : Model) (T : Test) (s : State) :=
  m.mass s * pair m s T knowledge * pair m s T reasoning * pair m s T prior

theorem isolateMoment (m l z : Model) (s : State) (b : Bool) (hz : z=m ∨ z=l) :
    moment z (isolate m l s) b =
      load z (isolate m l s) s * (if b then z.correct s else 1) := by
  apply uniqueSum _ s
  intro t ne
  have kill (c : Skill) (d : read t c≠read s c) : pair z t (isolate m l s) c=0 := by
    have e : (!(read s c))=read t c := by cases h : read s c <;> cases i : read t c <;> grind
    rcases hz with rfl|rfl <;> simp [pair,isolate,factor,e] <;> grind
  have u : read t knowledge≠read s knowledge ∨ read t reasoning≠read s reasoning ∨
      read t prior≠read s prior := by cases t; cases s; simp [read] at *; grind
  rcases u with h|h|h
  · rw [kill knowledge h]; grind
  · rw [kill reasoning h]; grind
  · rw [kill prior h]; grind
end Boundless.Curated.CS_H_CI_0099
#print axioms Boundless.Curated.CS_H_CI_0099.isolateMoment
