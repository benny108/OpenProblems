import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
-- Partial result for Boundless Research CS-H-CI-0038. Finite single-signal alternatives.
namespace Screen251
variable {I X : Type} [Fintype I] [Fintype X]

-- H i x is alternative mass at x restricted to screen hits for signal i.
-- r is the conditional probability of any rejection. The global null FDR is E₀ r.
-- Crediting every rejection on a hit dominates true discovery power.
theorem bound (H : I → X → ℝ) (w : I → ℝ) (p r : X → ℝ) (a b t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (hr : ∀ x, 0 ≤ r x ∧ r x ≤ 1) (hb : 0 ≤ b)
    (null : ∑ x, p x * r x ≤ a)
    (power : ∀ i, t ≤ ∑ x, H i x * r x) :
    t ≤ b*a + ∑ x, max ((∑ i, w i * H i x) - b*p x) 0 := by
  calc
    t = ∑ i, w i * t := by rw [← Finset.sum_mul, sw, one_mul]
    _ ≤ ∑ i, w i * ∑ x, H i x * r x :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (power i) (hw i)
    _ = ∑ x, (∑ i, w i * H i x) * r x := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ x, (b * (p x * r x) + max ((∑ i, w i * H i x) - b*p x) 0) := by
      apply Finset.sum_le_sum
      intro x _
      let u := (∑ i, w i * H i x) - b*p x
      have h : u * r x ≤ max u 0 := calc
        _ ≤ max u 0 * r x := mul_le_mul_of_nonneg_right (le_max_left _ _) (hr x).1
        _ ≤ max u 0 := mul_le_of_le_one_right (le_max_right _ _) (hr x).2
      unfold u at h
      linarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left null hb) (le_refl _)
end Screen251
#print axioms Screen251.bound

namespace Screen251
variable {I X : Type} [Fintype I] [Fintype X]

-- Under a balanced mixture, rejecting the screen with probability a is optimal.
-- We require nonempty screens. F is alternative probability mass times
-- the fraction of false discoveries when reporting the entire screen.
theorem balanced (H F : I → X → ℝ) (w : I → ℝ) (p : X → ℝ) (a b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b) (sp : ∑ x, p x = 1)
    (hit : ∀ i, ∑ x, H i x = b) (falseMass : ∀ i, ∑ x, F i x ≤ 1)
    (mix : ∀ x, ∑ i, w i * H i x = b*p x) :
    IsGreatest {t : ℝ | ∃ r : X → ℝ, (∀ x, 0 ≤ r x ∧ r x ≤ 1) ∧
      (∑ x, p x * r x ≤ a) ∧ (∀ i, ∑ x, F i x * r x ≤ a) ∧
      (∀ i, t ≤ ∑ x, H i x * r x)} (b*a) := by
  constructor
  · refine ⟨fun _ => a, fun _ => ha, ?_, ?_, ?_⟩
    · rw [← Finset.sum_mul, sp, one_mul]
    · intro i
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left ha.1 (falseMass i)
    · intro i
      rw [← Finset.sum_mul, hit i]
  · rintro t ⟨r, hr, hn, _, ht⟩
    have h := bound H w p r a b t hw sw hr hb hn ht
    simpa only [mix, sub_self, max_self, Finset.sum_const_zero, add_zero] using h
end Screen251
#print axioms Screen251.balanced

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
-- CS-H-CI-0038, finite randomized screen-constrained decision rules.
namespace Screen252
variable {X A I J : Type} [Fintype X] [Fintype A] [Fintype I] [Fintype J]

def score (K g : X → A → ℝ) := ∑ x, ∑ d, K x d * g x d

def rule (ok : X → A → Prop) (K : X → A → ℝ) :=
  (∀ x d, 0 ≤ K x d) ∧ (∀ x, ∑ d, K x d = 1) ∧
  (∀ x d, ¬ ok x d → K x d = 0)

def feasible (ok : X → A → Prop) (P : I → X → A → ℝ)
    (F : J → X → A → ℝ) (a t : ℝ) :=
  ∃ K, rule ok K ∧ (∀ i, t ≤ score K (P i)) ∧ (∀ j, score K (F j) ≤ a)

def mix (w : I → ℝ) (P : I → X → A → ℝ) (x : X) (d : A) :=
  ∑ i, w i * P i x d

lemma integrate (K : X → A → ℝ) (w : I → ℝ) (P : I → X → A → ℝ) :
    score K (mix w P) = ∑ i, w i * score K (P i) := by
  unfold score mix
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i x => ∑ d, w i * (K x d * P i x d))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (K x _) (w _)]

theorem dual (ok : X → A → Prop) (P : I → X → A → ℝ)
    (F : J → X → A → ℝ) (w : I → ℝ) (v : J → ℝ) (z : X → ℝ)
    (a t : ℝ) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (hv : ∀ j, 0 ≤ v j)
    (cap : ∀ x d, ok x d → mix w P x d ≤ z x + mix v F x d)
    (ht : feasible ok P F a t) :
    t ≤ ∑ x, z x + (∑ j, v j) * a := by
  obtain ⟨K, ⟨pos, mass, support⟩, hp, hf⟩ := ht
  have localCap (x : X) : (∑ d, K x d * mix w P x d) ≤
      z x + ∑ d, K x d * mix v F x d := by
    calc
      _ ≤ ∑ d, K x d * (z x + mix v F x d) := by
        apply Finset.sum_le_sum
        intro d _
        by_cases h : ok x d
        · exact mul_le_mul_of_nonneg_left (cap x d h) (pos x d)
        · simp [support x d h]
      _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul]
  calc
    t = ∑ i, w i * t := by rw [← Finset.sum_mul, sw, one_mul]
    _ ≤ ∑ i, w i * score K (P i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (hw i)
    _ = score K (mix w P) := (integrate K w P).symm
    _ ≤ (∑ x, z x) + score K (mix v F) := by
      unfold score
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => localCap x
    _ ≤ _ := by
      rw [integrate, Finset.sum_mul]
      exact add_le_add (le_refl _) (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hf j) (hv j))
end Screen252
#print axioms Screen252.dual

namespace Screen252
variable {X L I J : Type} [Fintype X] [Fintype L] [DecidableEq L]
  [Fintype I] [Fintype J]

noncomputable def power (truth : I → Finset L) (law : I → X → ℝ) (i : I) (x : X) (d : Finset L) : ℝ :=
  law i x * ((d ∩ truth i).card : ℝ) / (truth i).card

noncomputable def fdr (truth : J → Finset L) (law : J → X → ℝ) (j : J) (x : X) (d : Finset L) : ℝ :=
  law j x * ((d \ truth j).card : ℝ) / (max 1 d.card : ℕ)

def valid (law : I → X → ℝ) :=
  (∀ i x, 0 ≤ law i x) ∧ (∀ i, ∑ x, law i x = 1)

structure Experiment (X L I J : Type) [Fintype X] where
  screen : X → Finset L
  signal : I → Finset L
  alt : I → X → ℝ
  truth : J → Finset L
  law : J → X → ℝ
  altLaw : valid alt
  allLaw : valid law
  nonempty : ∀ i, (signal i).Nonempty
  covered : ∀ i, ∃ j, truth j = signal i ∧ law j = alt i
  global : ∃ j, truth j = ∅

theorem optimal (e : Experiment X L I J) (w : I → ℝ) (v : J → ℝ) (z : X → ℝ)
    (a : ℝ) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (hv : ∀ j, 0 ≤ v j)
    (cap : ∀ x d, d ⊆ e.screen x →
      mix w (power e.signal e.alt) x d ≤ z x + mix v (fdr e.truth e.law) x d)
    (attain : feasible (fun x d => d ⊆ e.screen x) (power e.signal e.alt)
      (fdr e.truth e.law) a ((∑ x, z x) + (∑ j, v j) * a)) :
    IsGreatest {t | feasible (fun x d => d ⊆ e.screen x) (power e.signal e.alt)
      (fdr e.truth e.law) a t} ((∑ x, z x) + (∑ j, v j) * a) := by
  exact ⟨attain, fun _ ht => dual _ _ _ w v z a _ hw sw hv cap ht⟩
end Screen252
#print axioms Screen252.optimal

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
-- Nonnegative feasibility alternative for finite screening LPs.
namespace Screen253
variable {I D : Type} [Fintype I]

lemma extend (a b : I → ℝ) (neg : ∀ i, a i ≤ 0 → b i ≤ 0)
    (pair : ∀ i j, 0 < a i → a j < 0 → (-a j)*b i + a i*b j ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, b i ≤ a i*t := by
  classical
  let S := (Finset.univ.filter fun i => 0 < a i).image fun i => b i / a i
  let T := insert (0 : ℝ) S
  have ht : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨T.max' ht, Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_⟩
  intro j
  rcases lt_trichotomy (a j) 0 with hj|hj|hj
  · rw [mul_comm, ← le_div_iff_of_neg hj]
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact div_nonneg_of_nonpos (neg j hj.le) hj.le
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have h := (Finset.mem_filter.mp hi).2
    rw [le_div_iff_of_neg hj, div_mul_eq_mul_div, le_div_iff₀ h]
    nlinarith [pair i j h hj]
  · rw [hj, zero_mul]
    exact neg j hj.le
  · rw [mul_comm, ← div_le_iff₀ hj]
    have hm : b j / a j ∈ S :=
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
    exact Finset.le_max' T _ (Finset.mem_insert_of_mem hm)

def dot (u v : I → ℝ) := ∑ i, u i * v i

lemma transfer {R : Type} [Fintype R] (u : R → ℝ) (B : R → I → ℝ) (v : I → ℝ) :
    dot (fun i => ∑ r, u r * B r i) v = dot u (fun r => dot (B r) v) := by
  unfold dot
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem alternative (s : Finset D) :
    ∀ {J : Type} [Fintype J] (A : D → J → ℝ) (b : J → ℝ),
    (∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ d ∈ s, dot w (A d) ≤ 0) →
      dot w b ≤ 0) →
    ∃ x : D → ℝ, (∀ d, 0 ≤ x d) ∧ ∀ j, b j ≤ ∑ d ∈ s, A d j * x d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro J inst A b h
    refine ⟨fun _ => 0, fun _ => le_rfl, fun i => ?_⟩
    have g := h (fun j => if j = i then 1 else 0)
      (by intro j; split <;> simp) (by simp)
    simpa [dot] using g
  | @insert d s hd ih =>
    intro J inst A b h
    let a := A d
    let e (i : J) (j : J) : ℝ := if j = i then 1 else 0
    let B : J ⊕ (J × J) → J → ℝ := Sum.elim
      (fun i j => if a i ≤ 0 then e i j else 0)
      (fun p j => if 0 < a p.1 ∧ a p.2 < 0 then
        (-a p.2)*e p.1 j + a p.1*e p.2 j else 0)
    have pos (r) (j) : 0 ≤ B r j := by
      have he (i) : 0 ≤ e i j := by unfold e; split <;> simp
      rcases r with i|⟨i,k⟩
      · simp only [B, Sum.elim_inl]; split; exact he _; exact le_rfl
      · simp only [B, Sum.elim_inr]; split
        · rename_i hh
          exact add_nonneg (mul_nonneg (neg_nonneg.mpr hh.2.le) (he _))
            (mul_nonneg hh.1.le (he _))
        · exact le_rfl
    have single (v : J → ℝ) (i) (hi : a i ≤ 0) :
        dot (B (.inl i)) v = v i := by simp [dot, B, hi, e]
    have two (v : J → ℝ) (i k) (hi : 0 < a i) (hk : a k < 0) :
        dot (B (.inr (i,k))) v = -a k*v i + a i*v k := by
      simp [dot, B, hi, hk, e, add_mul, Finset.sum_add_distrib]
    have non (r) : dot (B r) a ≤ 0 := by
      rcases r with i|⟨i,k⟩
      · by_cases hi : a i ≤ 0
        · rw [single a i hi]; exact hi
        · simp [dot, B, hi]
      · by_cases hh : 0 < a i ∧ a k < 0
        · rw [two a i k hh.1 hh.2]; linarith
        · simp [dot, B, hh]
    obtain ⟨x,hx,hs⟩ := ih (fun l r => dot (B r) (A l)) (fun r => dot (B r) b)
      (by
        intro u hu hc
        rw [← transfer]
        apply h
        · intro j; exact Finset.sum_nonneg fun r _ => mul_nonneg (hu r) (pos r j)
        intro l hl
        rw [transfer]
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact Finset.sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (hu r) (non r)
        · exact hc l hl)
    let rem (j) := b j - ∑ l ∈ s, A l j * x l
    obtain ⟨t,ht,hh⟩ := extend a rem (by
      intro i hi
      have g := hs (.inl i)
      simp only [single _ i hi] at g
      exact sub_nonpos.mpr g) (by
      intro i k hi hk
      have g := hs (.inr (i,k))
      simp only [two _ i k hi hk, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum] at g
      unfold rem
      linarith)
    refine ⟨fun l => if l = d then t else x l, ?_, ?_⟩
    · intro l; dsimp only; split; exact ht; exact hx l
    intro j
    dsimp only
    rw [Finset.sum_insert hd, ite_eq_left rfl]
    have g : (∑ l ∈ s, A l j * (if l = d then t else x l)) =
        ∑ l ∈ s, A l j * x l := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [ite_eq_right (show l ≠ d from fun eq => hd (eq ▸ hl))]
    rw [g]
    exact sub_le_iff_le_add.mp (hh j)
end Screen253
#print axioms Screen253.alternative
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Screen254
open Screen252 Screen253
variable {X A I J : Type} [Fintype X] [Fintype A] [Fintype I] [Fintype J]
open scoped Classical

noncomputable def row (P : I → X → A → ℝ) (F : J → X → A → ℝ)
    (x : X) (d : A) : I ⊕ J ⊕ X ⊕ X → ℝ :=
  Sum.elim (fun i => P i x d) (Sum.elim (fun j => -F j x d)
    (Sum.elim (fun y => if x = y then 1 else 0) (fun y => if x = y then -1 else 0)))

def rhs (a t : ℝ) : I ⊕ J ⊕ X ⊕ X → ℝ :=
  Sum.elim (fun _ => t) (Sum.elim (fun _ => -a) (Sum.elim (fun _ => 1) (fun _ => -1)))

theorem converse (ok : X → A → Prop) (P : I → X → A → ℝ)
    (F : J → X → A → ℝ) (a t : ℝ)
    (h : ∀ w : I ⊕ J ⊕ X ⊕ X → ℝ, (∀ i, 0 ≤ w i) →
       (∀ x d, ok x d → dot w (row P F x d) ≤ 0) →
       dot w (rhs a t) ≤ 0) : feasible ok P F a t := by
  let M (p : X × A) := if ok p.1 p.2 then row P F p.1 p.2 else 0
  obtain ⟨u, hu, g⟩ := alternative Finset.univ M (rhs a t) (by
    intro w hw hc
    apply h w hw
    intro x d hd
    simpa [M, hd] using hc (x,d) (Finset.mem_univ _))
  let K (x : X) (d : A) := if ok x d then u (x,d) else 0
  have proj (i : I ⊕ J ⊕ X ⊕ X) :
      rhs a t i ≤ ∑ x, ∑ d, K x d * row P F x d i := by
    specialize g i
    rw [Fintype.sum_prod_type] at g
    refine g.trans_eq ?_
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : ok x d <;> simp [K, M, hd, mul_comm]
  refine ⟨K, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x d; dsimp [K]; split; exact hu _; exact le_rfl
  · intro y
    have lo := proj (.inr (.inr (.inl y)))
    have hi := proj (.inr (.inr (.inr y)))
    simp [row, rhs] at lo hi
    exact le_antisymm hi lo
  · intro x d hd; simp [K, hd]
  · intro i; simpa [score, row, rhs] using proj (.inl i)
  · intro j; simpa [score, row, rhs, Finset.sum_neg_distrib] using proj (.inr (.inl j))
#print axioms Screen254.converse

theorem criterion (ok : X → A → Prop) (P : I → X → A → ℝ)
    (F : J → X → A → ℝ) (a t : ℝ) :
    feasible ok P F a t ↔
    ∀ w : I ⊕ J ⊕ X ⊕ X → ℝ, (∀ i, 0 ≤ w i) →
       (∀ x d, ok x d → dot w (row P F x d) ≤ 0) →
       dot w (rhs a t) ≤ 0 := by
  refine ⟨?_, converse ok P F a t⟩
  rintro ⟨K, ⟨pos,mass,supp⟩, hp,hf⟩ w hw cap
  have g (i : I ⊕ J ⊕ X ⊕ X) :
      rhs a t i ≤ ∑ x, ∑ d, K x d * row P F x d i := by
    rcases i with i|j|y|y
    · exact hp i
    · simpa [row,rhs,score,Finset.sum_neg_distrib] using hf j
    · simp [row,rhs,mass]
    · simp [row,rhs,mass]
  calc
    _ ≤ ∑ i, w i * ∑ x, ∑ d, K x d * row P F x d i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (g i) (hw i)
    _ = ∑ x, ∑ d, K x d * dot w (row P F x d) := by
      unfold dot
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp_rw [mul_left_comm (K x _) (w _)]
    _ ≤ 0 := by
      apply Finset.sum_nonpos
      intro x _
      apply Finset.sum_nonpos
      intro d _
      by_cases hd : ok x d
      · exact mul_nonpos_of_nonneg_of_nonpos (pos x d) (cap x d hd)
      · simp [supp x d hd]
end Screen254
#print axioms Screen254.criterion
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Screen255
open Screen252 Screen253 Screen254
variable {X A I J : Type} [Fintype X] [Fintype A] [Fintype I] [Fintype J]
open scoped Classical
lemma sumdiv (f : I → ℝ) (s : ℝ) : (∑ i, f i) / s = ∑ i, f i / s := by simp only [div_eq_mul_inv, Finset.sum_mul]
theorem normalized (ok : X → A → Prop) (P : I → X → A → ℝ)
    (F : J → X → A → ℝ) (a t : ℝ) (base : feasible ok P F a 0) :
    feasible ok P F a t ↔
      ∀ (w : I → ℝ) (v : J → ℝ) (z : X → ℝ), (∀ i, 0 ≤ w i) →
      ∑ i, w i = 1 → (∀ j, 0 ≤ v j) →
      (∀ x d, ok x d → mix w P x d ≤ z x + mix v F x d) →
      t ≤ (∑ x, z x) + (∑ j, v j)*a := by
  constructor
  · exact fun ht w v z hw sw hv cap => dual ok P F w v z a t hw sw hv cap ht
  intro h
  apply converse
  intro u hu hc
  let w (i : I) := u (.inl i)
  let v (j : J) := u (.inr (.inl j))
  let z (x : X) := u (.inr (.inr (.inr x))) - u (.inr (.inr (.inl x)))
  let s := ∑ i, w i
  have val (r : ℝ) : dot u (rhs a r) = s*r - (∑ j, v j)*a - ∑ x, z x := by
    simp [dot, rhs, Fintype.sum_sum_type, s, w, v, z, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.sum_neg_distrib]
    ring
  rw [val]
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hu _
  rcases hs.eq_or_lt with he|hp
  · have h0 := (criterion ok P F a 0).mp base u hu hc
    rw [val, ← he] at h0
    simpa [← he] using h0 
  have cap (x : X) (d : A) (o : ok x d) : mix w P x d ≤ z x + mix v F x d := by
    have g := hc x d o
    simp [dot, row, Fintype.sum_sum_type, Finset.sum_neg_distrib] at g
    unfold mix w v z
    linarith
  have g := h (fun i => w i / s) (fun j => v j / s) (fun x => z x / s)
    (fun i => div_nonneg (hu _) hp.le)
    (by rw [← sumdiv]; exact div_self hp.ne')
    (fun j => div_nonneg (hu _) hp.le) (by
      intro x d o
      simp only [mix, div_mul_eq_mul_div, ← sumdiv, ← add_div]
      exact div_le_div_of_nonneg_right (cap x d o) hp.le)
  rw [← sumdiv, ← sumdiv, div_mul_eq_mul_div, ← add_div,
    le_div_iff₀ hp] at g
  linarith
#print axioms Screen255.normalized

noncomputable def costs (ok : X → A → Prop) (P : I → X → A → ℝ)
    (F : J → X → A → ℝ) (a : ℝ) : Set ℝ :=
  {c | ∃ (w : I → ℝ) (v : J → ℝ) (z : X → ℝ), (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧ (∀ j, 0 ≤ v j) ∧
      (∀ x d, ok x d → mix w P x d ≤ z x + mix v F x d) ∧
      c = (∑ x, z x) + (∑ j, v j)*a}

theorem value [Nonempty I] (ok : X → A → Prop) (P : I → X → A → ℝ)
    (F : J → X → A → ℝ) (a : ℝ) (base : feasible ok P F a 0) :
    IsGreatest {t | feasible ok P F a t} (sInf (costs ok P F a)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have ne : (costs ok P F a).Nonempty := by
    refine ⟨_, (fun j => if j = i then 1 else 0), fun _ => 0,
      (fun x => ∑ d, |P i x d|), ?_, ?_, fun _ => le_rfl, ?_, rfl⟩
    · intro j; dsimp only; split <;> simp
    · simp
    · intro x d _
      simp only [mix, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |P i x l|)
        (fun l _ => abs_nonneg _) (Finset.mem_univ d))
  have lb (t) (ht : feasible ok P F a t) : t ∈ lowerBounds (costs ok P F a) := by
    rintro _ ⟨w,v,z,hw,sw,hv,hc,rfl⟩
    exact dual ok P F w v z a t hw sw hv hc ht
  constructor
  · apply (normalized ok P F a _ base).mpr
    intro w v z hw sw hv hc
    exact csInf_le ⟨0, lb 0 base⟩ ⟨w,v,z,hw,sw,hv,hc,rfl⟩
  · exact fun t ht => le_csInf ne (lb t ht)
#print axioms Screen255.value

variable {L : Type} [Fintype L] [DecidableEq L]

theorem screening [Nonempty I] (e : Experiment X L I J) (a : ℝ) (ha : 0 ≤ a) :
    IsGreatest {t | feasible (fun x d => d ⊆ e.screen x) (power e.signal e.alt)
      (fdr e.truth e.law) a t}
      (sInf (costs (fun x d => d ⊆ e.screen x) (power e.signal e.alt)
        (fdr e.truth e.law) a)) := by
  apply value
  refine ⟨fun _ d => if d = ∅ then 1 else 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x d; dsimp only; split <;> simp
  · intro x; simp
  · intro x d hd
    have h : d ≠ ∅ := fun eq => hd (eq.symm ▸ Finset.empty_subset _)
    simp [h]
  · intro i; simp [score, power]
  · intro j; simpa [score, fdr] using ha
end Screen255
#print axioms Screen255.screening
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Screen256
open Screen252 Screen253 Screen255
open scoped Classical
variable {X A I J : Type} [Fintype X] [Fintype A] [Fintype I] [Fintype J]
lemma closedLP {D R : Type} [Fintype D] [Fintype R]
    (M : D → R → ℝ) (b : R → ℝ) (f : D → ℝ)
    (S : Set ℝ) (ne : S.Nonempty)
    (repr : ∀ c ∈ S, ∃ u : D → ℝ, (∀ d, 0 ≤ u d) ∧
      (∀ r, b r ≤ ∑ d, M d r * u d) ∧ dot u f = c) :
    ∃ u : D → ℝ, (∀ d, 0 ≤ u d) ∧ (∀ r, b r ≤ ∑ d, M d r * u d) ∧
      dot u f ≤ sInf S := by
  let N (d : D) : Option R → ℝ := fun o => Option.elim o (-f d) (M d)
  let B (c : ℝ) : Option R → ℝ := fun o => Option.elim o (-c) b
  obtain ⟨u,hu,g⟩ := alternative Finset.univ N (B (sInf S)) (by
    intro w hw hc
    have aux (c) (h : c ∈ S) : dot w (B c) ≤ 0 := by
      obtain ⟨v,hv,hm,rfl⟩ := repr c h
      have l (r : Option R) : B (dot v f) r ≤ ∑ d, N d r * v d := by
        cases r with
        | some i => exact hm i
        | none => simp [N,B,dot,Finset.sum_neg_distrib,mul_comm]
      calc
        _ ≤ ∑ r, w r * ∑ d, N d r * v d :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (l r) (hw r)
        _ = ∑ d, dot w (N d) * v d := by
          simp_rw [dot, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        _ ≤ 0 := Finset.sum_nonpos fun d hd => mul_nonpos_of_nonpos_of_nonneg (hc d hd) (hv d)
    simp [dot, Fintype.sum_option, B] at aux ⊢
    rcases (hw none).eq_or_lt with he|hp
    · obtain ⟨c,hc'⟩ := ne
      simpa [← he] using aux c hc'
    have lb : (∑ r, w (some r) * b r) / w none ≤ sInf S := by
      apply le_csInf ne
      intro c h
      rw [div_le_iff₀ hp]
      linarith [aux c h]
    rw [div_le_iff₀ hp] at lb
    linarith)
  refine ⟨u,hu,fun r => g (some r), ?_⟩
  simpa [B,N,dot,Finset.sum_neg_distrib,mul_comm] using g none

open Screen254
theorem minimum [Nonempty I] (ok : X → A → Prop) (P : I → X → A → ℝ)
    (F : J → X → A → ℝ) (a : ℝ) (base : feasible ok P F a 0) :
    IsLeast (costs ok P F a) (sInf (costs ok P F a)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have ne : (costs ok P F a).Nonempty := by
    refine ⟨_, (fun j => if j = i then 1 else 0), fun _ => 0,
      (fun x => ∑ d, |P i x d|), ?_, ?_, fun _ => le_rfl, ?_, rfl⟩
    · intro j; dsimp only; split <;> simp
    · simp
    · intro x d _
      simp only [mix, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |P i x l|)
        (fun l _ => abs_nonneg _) (Finset.mem_univ d))
  let M (l : I ⊕ J ⊕ X ⊕ X) : (X × A) ⊕ Bool → ℝ :=
    Sum.elim (fun p => if ok p.1 p.2 then -row P F p.1 p.2 l else 0)
      (fun b => Sum.elim (fun _ => if b then 1 else -1) (fun _ => 0) l)
  let B : (X × A) ⊕ Bool → ℝ := Sum.elim (fun _ => 0) (fun b => if b then 1 else -1)
  let f (l : I ⊕ J ⊕ X ⊕ X) := -rhs a 0 l
  have expand (u : I ⊕ J ⊕ X ⊕ X → ℝ) :
      dot u f = (∑ x, (u (.inr (.inr (.inr x))) - u (.inr (.inr (.inl x))))) +
        (∑ j, u (.inr (.inl j))) * a := by
    simp [dot, f, rhs, Fintype.sum_sum_type, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.sum_neg_distrib]
    ring
  have eq (u : I ⊕ J ⊕ X ⊕ X → ℝ) :
      (∀ r, B r ≤ ∑ l, M l r * u l) ↔
      (∑ i, u (.inl i) = 1) ∧
      ∀ x d, ok x d → mix (fun i => u (.inl i)) P x d ≤
        (u (.inr (.inr (.inr x))) - u (.inr (.inr (.inl x)))) +
        mix (fun j => u (.inr (.inl j))) F x d := by
    constructor
    · intro g
      constructor
      · have g1 := g (.inr true)
        have g2 := g (.inr false)
        simp [B,M,Fintype.sum_sum_type,Finset.sum_neg_distrib] at g1 g2
        exact le_antisymm g2 g1
      intro x d ho
      have k := g (.inl (x,d))
      simp [B,M,ho,row,Fintype.sum_sum_type,Finset.sum_neg_distrib] at k
      unfold mix
      simp_rw [mul_comm (u _) _]
      linarith
    · rintro ⟨hw,g⟩ (⟨x,d⟩|b)
      · by_cases ho : ok x d
        · have k := g x d ho
          unfold mix at k
          simp_rw [mul_comm (u _) _] at k
          simp [B,M,ho,row,Fintype.sum_sum_type,Finset.sum_neg_distrib]
          linarith
        · simp [B,M,ho]
      · cases b <;> simp [B,M,Fintype.sum_sum_type,Finset.sum_neg_distrib,hw]
  obtain ⟨u,hu,hm,hc⟩ := closedLP M B f _ ne (by
    rintro _ ⟨w,v,z,hw,sw,hv,cap,rfl⟩
    let y : I ⊕ J ⊕ X ⊕ X → ℝ :=
      Sum.elim w (Sum.elim v (Sum.elim (fun x => max (-z x) 0) (fun x => max (z x) 0)))
    have hz (x : X) : y (.inr (.inr (.inr x))) - y (.inr (.inr (.inl x))) = z x := by
      simp only [y,Sum.elim_inr,Sum.elim_inl]
      rcases le_total (z x) 0 with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    refine ⟨y, ?_, (eq y).mpr ⟨sw, ?_⟩, ?_⟩
    · rintro (l|l|l|l)
      · exact hw _
      · exact hv _
      · exact le_max_right _ _
      · exact le_max_right _ _
    · intro x d ho
      rw [hz]
      exact cap x d ho
    · rw [expand]; simp_rw [hz]; rfl)
  have member : dot u f ∈ costs ok P F a :=
    ⟨_,_,_,fun _ => hu _, ((eq u).mp hm).1, fun _ => hu _, ((eq u).mp hm).2, expand u⟩
  have lb : sInf (costs ok P F a) ∈ lowerBounds (costs ok P F a) := by
    rintro _ ⟨w,v,z,hw,sw,hv,cap,rfl⟩
    exact dual ok P F w v z a _ hw sw hv cap (value ok P F a base).1
  exact ⟨(le_antisymm hc (lb member)) ▸ member, lb⟩
#print axioms Screen256.minimum

theorem sharp {L : Type} [Fintype L] [DecidableEq L] [Nonempty I]
    (e : Experiment X L I J) (a : ℝ) (ha : 0 ≤ a) :
    ∃ t, IsGreatest {r | feasible (fun x d => d ⊆ e.screen x) (power e.signal e.alt)
      (fdr e.truth e.law) a r} t ∧
      IsLeast (costs (fun x d => d ⊆ e.screen x) (power e.signal e.alt)
        (fdr e.truth e.law) a) t := by
  refine ⟨_, screening e a ha, minimum _ _ _ _ ?_⟩
  refine ⟨fun _ d => if d = ∅ then 1 else 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x d; dsimp only; split <;> simp
  · intro x; simp
  · intro x d hd
    have h : d ≠ ∅ := fun eq => hd (eq.symm ▸ Finset.empty_subset _)
    simp [h]
  · intro i; simp [score, power]
  · intro j; simpa [score, fdr] using ha
end Screen256
#print axioms Screen256.sharp
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
-- CS-H-CI-0038. Binary causal testing with a random screen and one-sided validation.
namespace Screen257
open Screen252
-- none = failed screen, some false = passed with no response, some true = response
def ok (x : Option Bool) (d : Bool) : Prop := d = true → x ≠ none
def payoff (b r : ℝ) (_ : Unit) (x : Option Bool) (d : Bool) : ℝ :=
  if d then x.elim 0 (fun y => if y then b*(1-r) else b*r) else 0
def loss (b : ℝ) (j : Bool) (x : Option Bool) (d : Bool) : ℝ :=
  if j = false ∧ x = some false ∧ d = true then b else 0

lemma powerEq (b r : ℝ) (K : Option Bool → Bool → ℝ) :
    score K (payoff b r ()) =
      K (some true) true * (b*(1-r)) + K (some false) true * (b*r) := by
  simp [score,payoff,Fintype.sum_option]

lemma nullEq (b : ℝ) (K : Option Bool → Bool → ℝ) :
    score K (loss b false) = K (some false) true * b := by
  simp [score,loss]

theorem exactPower (b r a : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 ≤ a) :
    IsGreatest {t | feasible ok (payoff b r) (loss b) a t}
      (b*(1-r) + min a b * r) := by
  have gate : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q*b = min a b := by
    rcases le_total b a with h|h
    · exact ⟨1, zero_le_one, le_rfl, by rw [one_mul,min_eq_right h]⟩
    rcases hb.eq_or_lt with he|hp
    · exact ⟨0, le_rfl, zero_le_one, by rw [min_eq_right (by linarith)]; linarith⟩
    exact ⟨a/b, div_nonneg ha hb, (div_le_one hp).mpr h,
      by rw [div_mul_cancel₀ _ hp.ne',min_eq_left h]⟩
  constructor
  · obtain ⟨q,hq,hq',eq⟩ := gate
    let p (x : Option Bool) := x.elim (0 : ℝ) (fun y => if y then 1 else q)
    let K (x : Option Bool) (d : Bool) := if d then p x else 1-p x
    refine ⟨K, ⟨?_,?_,?_⟩, ?_, ?_⟩
    · rintro (_|(_|_)) (_|_) <;> simp [K,p] <;> linarith
    · intro x; simp [K]
    · intro x d h
      cases d with
      | false => simp [ok] at h
      | true =>
        simp [ok] at h
        simp [h,K,p]
    · rintro ⟨⟩
      rw [powerEq, ← eq]
      simp [K,p,mul_assoc]
    · rintro (_|_)
      · rw [nullEq]; change q*b ≤ a; rw [eq]; exact min_le_left _ _
      · simpa [score,loss] using ha
  · rintro t ⟨K,⟨pos,mass,_⟩,ht,hf⟩
    have le (x) : K x true ≤ 1 := by
      have h := mass x
      rw [Fintype.sum_bool] at h
      linarith [pos x false]
    have h := hf false
    rw [nullEq] at h
    have g : K (some false) true * b ≤ min a b :=
      le_min h (mul_le_of_le_one_left hb (le _))
    have f := ht ()
    rw [powerEq, ← mul_assoc (K (some false) true) b r] at f
    exact f.trans (add_le_add (mul_le_of_le_one_left
      (mul_nonneg hb (sub_nonneg.mpr hr')) (le _)) (mul_le_mul_of_nonneg_right g hr))
#print axioms Screen257.exactPower

-- n+1 observational units and m validation opportunities
theorem missed (n m : ℕ) (a q : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let e := (1/2 : ℝ)^n
    let b := 1-e
    IsLeast {l | feasible ok (payoff b (q^m)) (loss b) a (1-l)}
      (e + max (b-a) 0 * q^m) := by
  intro e b
  have hb : 0 ≤ b := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have g := exactPower b (q^m) a hb (pow_nonneg hq _) (pow_le_one₀ hq hq') ha
  have h : 1-(e + max (b-a) 0 * q^m) = b*(1-q^m) + min a b * q^m := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
      unfold b
      ring
    · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h)]
      unfold b
      ring
  constructor
  · change feasible _ _ _ _ _
    rw [h]
    exact g.1
  · intro l hl
    have h1 : 1-l ≤ b*(1-q^m)+min a b*q^m := g.2 hl
    linarith

theorem noValidation (n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hs : a ≤ 1-(1/2 : ℝ)^n) :
    let b := 1-(1/2 : ℝ)^n
    IsGreatest {t | feasible ok (payoff b 1) (loss b) a t} a := by
  intro b
  have h := exactPower b 1 a (ha.trans hs) zero_le_one le_rfl ha
  simpa [min_eq_left (show a ≤ b from hs)] using h
end Screen257
#print axioms Screen257.missed
#print axioms Screen257.noValidation
