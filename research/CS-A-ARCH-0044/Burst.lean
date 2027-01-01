import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
/- CS-A-ARCH-0044. Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Burst
open Finset

-- Elapsed time and drift along a causal path. The budget at the
-- destination step pays for an excess over the static edge duration.
variable {V : Type}
structure Model (V : Type) where
  edge : V → V → ℕ → ℤ → Prop
  excess : V → ℕ → ℤ
  phase : V → ℤ
  rate : ℤ
  budget : ℕ → ℤ
  staticBound : ∀ u v d c, edge u v d c →
    phase u + c ≤ phase v + rate * d
  positive : ∀ u v d c, edge u v d c → 0 < d
  burstBound : ∀ v t, excess v (t+1) ≤ budget (t+1) - budget t
  mono : Monotone budget

variable (M : Model V)
inductive Path : V → ℕ → V → ℕ → ℤ → Prop
  | start (v t) : Path v t v t 0
  | next {x s u t v d c y} : Path x s u t y → M.edge u v d c →
      Path x s v (t+d) (y+c+M.excess v (t+d))

theorem pathBound {x s v t y} (h : Path M x s v t y) :
    y ≤ M.rate * ((t:ℤ)-s) + M.phase v - M.phase x + (M.budget t - M.budget s) := by
  induction h with
  | start => simp
  | @next u t v d c y _ e ih =>
    have pd := M.positive u v d c e
    have b := M.burstBound v (t+d-1)
    rw [Nat.sub_add_cancel (by omega)] at b
    have a : M.budget t ≤ M.budget (t+d-1) := M.mono (by omega)
    have z := M.staticBound u v d c e
    push_cast
    linarith

-- One stream of simultaneous net reservations. Empty prefix included.
def need : List ℤ → ℤ
  | [] => 0
  | x::xs => max 0 (x + need xs)

theorem safe (xs : List ℤ) (b : ℤ) :
    need xs ≤ b ↔ ∀ l r : List ℤ, xs = l ++ r → l.sum ≤ b := by
  induction xs generalizing b with
  | nil => simp [need]
  | cons x xs ih =>
    rw [need,max_le_iff,← le_sub_iff_add_le',ih]
    constructor
    · rintro ⟨a,c⟩ (_|⟨y,l⟩) r e
      · exact a
      obtain ⟨rfl,z⟩ := List.cons.inj e
      rw [List.sum_cons]
      linarith [c l r z]
    · intro h
      refine ⟨h [] _ rfl,?_⟩
      intro l r z
      have t := h (x::l) r (by simp [z])
      rw [List.sum_cons] at t
      linarith

theorem combine (xs ys : List ℤ) :
    need (xs ++ ys) = max (need xs) (xs.sum + need ys) := by
  induction xs with
  | nil =>
    have nn : 0 ≤ need ys := by cases ys <;> simp [need]
    simp [need,nn]
  | cons x xs ih =>
    rw [List.cons_append,need,ih,List.sum_cons,need]
    omega

variable {Ω E : Type} [Fintype Ω] [Fintype E]

def peak (events : E → List ℤ) := univ.sup fun e => (need (events e)).toNat

def fits (events : E → List ℤ) (b : ℕ) :=
  ∀ e, ∀ l r : List ℤ, events e = l ++ r → l.sum ≤ (b : ℤ)

omit [Fintype Ω] in
theorem capacity (events : E → List ℤ) (b : ℕ) :
    peak events ≤ b ↔ fits events b := by
  simp [peak,Finset.sup_le_iff,Int.toNat_le,safe,fits]

def covered (events : Ω → E → List ℤ) (mass : Ω → ℕ) (b : ℕ) :=
  ∑ w, if peak (events w) ≤ b then mass w else 0

theorem quantile (events : Ω → E → List ℤ) (mass : Ω → ℕ)
    (target : ℕ) (h : target ≤ ∑ w, mass w) :
    ∃ b : ℕ, ∀ c, target ≤ covered events mass c ↔ b ≤ c := by
  have ok : ∃ c, target ≤ covered events mass c := by
    let f := fun w => peak (events w)
    refine ⟨univ.sup f,h.trans ?_⟩
    apply sum_le_sum
    intro w hw
    rw [ite_eq_left (show peak (events w) ≤ univ.sup f from Finset.le_sup (f:=f) hw)]
  refine ⟨Nat.find ok,fun c => ⟨fun t => Nat.find_min' ok t,?_⟩⟩
  intro e
  apply (Nat.find_spec ok).trans
  apply sum_le_sum
  intro w _
  split <;> split <;> omega

end Burst
#print axioms Burst.pathBound
#print axioms Burst.capacity
#print axioms Burst.combine
#print axioms Burst.quantile
