import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/- OP-AR1715. Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0046
open Finset
noncomputable section

abbrev Layout (n b : ℕ) := Fin n → Fin b
abbrev Bundle (n : ℕ) := Finset (Fin n)
abbrev Pool (n : ℕ) := List (Bundle n)
variable {n b : ℕ}

def stalls (f : Layout n b) (u : Bundle n) : ℕ :=
  u.sup fun i => (u.filter fun j => f j = f i).card - 1

def rate (f : Layout n b) (p : Pool n) : ℚ :=
  ((p.map (stalls f)).sum : ℚ) / p.length

def clean (p : Finset (Pool n)) (f : Layout n b) :=
  ∀ a ∈ p, ∀ u ∈ a, stalls f u = 0

def adjacent (p : Finset (Pool n)) (i j : Fin n) :=
  i ≠ j ∧ ∃ a ∈ p, ∃ u ∈ a, i ∈ u ∧ j ∈ u

def chromatic (p : Finset (Pool n)) : ℕ :=
  sInf {k : ℕ | ∃ f : Layout n k, ∀ i j, adjacent p i j → f i ≠ f j}

-- Name each class by its first address. Retain only fixed-point representatives.
def partitions (n b : ℕ) : Finset (Layout n n) :=
  univ.filter fun f => (univ.image f).card ≤ b ∧
    ∀ i, f i ≤ i ∧ f (f i) = f i

def Banks : Prop :=
  ∀ (n b : ℕ), 0 < n → 0 < b → ∀ (p : Finset (Pool n)) (hp : p.Nonempty),
    (∀ a ∈ p, a ≠ []) →
    ((∃ f : Layout n b, clean p f) ↔ chromatic p ≤ b) ∧
    ∃ h : (partitions n b).Nonempty,
      let bound := (partitions n b).inf' h fun f => p.sup' hp (rate f)
      (∀ f : Layout n b, bound ≤ p.sup' hp (rate f)) ∧
      (∃ f : Layout n b, bound = p.sup' hp (rate f)) ∧
      (0 < bound ↔ b < chromatic p)

abbrev Shape := ℕ × ℕ × ℕ
abbrev History := List Shape

structure Device (n b m : ℕ) where
  R : ℕ
  P : ℕ
  rows : Fin m → ℕ
  cols : Fin m → ℕ
  ports : ∀ i, 0 < rows i ∧ rows i ≤ R ∧ R ≤ cols i ∧ rows i + cols i = P
  distinct : Function.Injective rows
  trace : Shape → Fin m → Pool n
  ideal : Shape → Fin m → ℕ
  drain : Fin m → Fin m → ℕ
  reorg : ℕ
  base : ℝ
  gamma : ℝ
  clock : 0 < base ∧ 0 ≤ gamma

variable {m : ℕ}
abbrev Menu (m : ℕ) := {s : Finset (Fin m) // s.Nonempty}
abbrev Act (n b : ℕ) (s : Menu m) := ↥s.val × Layout n b

def period (d : Device n b m) (s : Menu m) :=
  d.base * (1 + d.gamma * (Real.log s.val.card / Real.log 2))

def cycles (d : Device n b m) {s : Menu m} (x : Shape)
    (prev : Option (Act n b s)) (a : Act n b s) : ℕ :=
  d.ideal x a.1 + ((d.trace x a.1).map (stalls a.2)).sum +
    match prev with
    | none => 0
    | some z => d.drain z.1 a.1 + if z.2 = a.2 then 0 else d.reorg

-- Conditional probabilities may leave mass for stopping.
structure Work where
  next : History → Finset Shape
  prob : History → Shape → ℝ
  valid : ∀ h, (∀ x ∈ next h, 0 ≤ prob h x) ∧ (∑ x ∈ next h, prob h x) ≤ 1

abbrev Policy (n b : ℕ) (s : Menu m) :=
  History → Option (Act n b s) → Act n b s

def cost (d : Device n b m) (w : Work) {s : Menu m} (π : Policy n b s) :
    ℕ → History → Option (Act n b s) → ℝ
  | 0, _, _ => 0
  | t+1, h, z => ∑ x ∈ w.next h, w.prob h x *
      (let a := π (x::h) z
       (cycles d x z a : ℝ) + cost d w π t (x::h) (some a))

def bell (d : Device n b m) (w : Work) (s : Menu m)
    (ha : (univ : Finset (Act n b s)).Nonempty) :
    ℕ → History → Option (Act n b s) → ℝ
  | 0, _, _ => 0
  | t+1, h, z => ∑ x ∈ w.next h, w.prob h x *
      (univ.inf' ha fun a => (cycles d x z a : ℝ) + bell d w s ha t (x::h) (some a))

def Online : Prop :=
  ∀ (n b m : ℕ), 0 < b → 0 < m → ∀ (d : Device n b m) (w : Work) (T : ℕ),
    ∃ ha : ∀ s : Menu m, (univ : Finset (Act n b s)).Nonempty,
    ∃ s : Menu m, ∃ π : Policy n b s,
      cost d w π T [] none = bell d w s (ha s) T [] none ∧
      (∀ u : Menu m, period d s * bell d w s (ha s) T [] none ≤
        period d u * bell d w u (ha u) T [] none) ∧
      (∀ u : Menu m, ∀ ρ : Policy n b u, period d s * cost d w π T [] none ≤
        period d u * cost d w ρ T [] none)

def OpenProblem : Prop := Banks ∧ Online
end
end Boundless.Curated.CS_A_ARCH_0046
namespace Boundless.Curated.CS_A_ARCH_0046
open Finset
variable {n b m : ℕ} {s : Menu m}

theorem bellLower (d : Device n b m) (w : Work)
    (ha : (univ : Finset (Act n b s)).Nonempty) (π : Policy n b s)
    (t : ℕ) (h : History) (z : Option (Act n b s)) :
    bell d w s ha t h z ≤ cost d w π t h z := by
  induction t generalizing h z with
  | zero => simp [bell,cost]
  | succ t ih =>
    rw [bell,cost]
    apply sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_left _ ((w.valid h).1 x hx)
    exact (inf'_le _ (mem_univ (π (x::h) z))).trans
      (add_le_add le_rfl (ih (x::h) (some (π (x::h) z))))

theorem attain (d : Device n b m) (w : Work)
    (ha : (univ : Finset (Act n b s)).Nonempty) (T : ℕ) :
    ∃ π : Policy n b s, cost d w π T [] none = bell d w s ha T [] none := by
  classical
  let Q := fun (x : Shape) (u : History) (z : Option (Act n b s)) (a : Act n b s) =>
    (cycles d x z a : ℝ) + bell d w s ha (T-u.length) u (some a)
  have pick (x : Shape) (u : History) (z : Option (Act n b s)) :
      ∃ a, univ.inf' ha (Q x u z) = Q x u z a := by
    obtain ⟨a,_,e⟩ := exists_mem_eq_inf' ha (Q x u z)
    exact ⟨a,e⟩
  let π : Policy n b s := fun u z => (pick (u.headD (0,0,0)) u z).choose
  have aux (t : ℕ) (h : History) (z : Option (Act n b s)) (ht : t+h.length = T) :
      cost d w π t h z = bell d w s ha t h z := by
    induction t generalizing h z with
    | zero => simp [cost,bell]
    | succ t ih =>
      rw [cost,bell]
      apply sum_congr rfl
      intro x _
      congr 1
      have eq : univ.inf' ha (Q x (x::h) z) = Q x (x::h) z (π (x::h) z) := (pick x (x::h) z).choose_spec
      unfold Q at eq
      rw [show T-(x::h).length = t by simp; omega] at eq
      dsimp only
      rw [ih (x::h) _ (by simp; omega)]
      exact eq.symm
  exact ⟨π,aux T [] none (by simp)⟩
theorem onlineAnswer : Online := by
  classical
  intro n b m hb hm d w T
  have ha (u : Menu m) : (univ : Finset (Act n b u)).Nonempty := by
    obtain ⟨i,hi⟩ := u.property
    exact ⟨(⟨i,hi⟩,fun _ => ⟨0,hb⟩),mem_univ _⟩
  have hu : (univ : Finset (Menu m)).Nonempty :=
    ⟨⟨{⟨0,hm⟩},singleton_nonempty _⟩,mem_univ _⟩
  let F := fun u : Menu m => period d u * bell d w u (ha u) T [] none
  obtain ⟨s,_,e⟩ := exists_mem_eq_inf' hu F
  have best (u : Menu m) : F s ≤ F u := e.ge.trans (inf'_le F (mem_univ u))
  obtain ⟨π,r⟩ := attain d w (ha s) T
  refine ⟨ha,s,π,r,best,?_⟩
  intro u ρ
  rw [r]
  apply (best u).trans
  apply mul_le_mul_of_nonneg_left (bellLower d w (ha u) ρ T [] none)
  have c : (1:ℝ) ≤ u.val.card := by exact_mod_cast card_pos.mpr u.property
  exact mul_nonneg d.clock.1.le (add_nonneg zero_le_one (mul_nonneg d.clock.2
    (div_nonneg (Real.log_nonneg c) (Real.log_nonneg (by norm_num)))))

end Boundless.Curated.CS_A_ARCH_0046
#print axioms Boundless.Curated.CS_A_ARCH_0046.onlineAnswer
