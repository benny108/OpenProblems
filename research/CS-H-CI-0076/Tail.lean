import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
-- Bin Huang, ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Tail
variable {I : Type} [Fintype I]
def feasible (p : I → ℝ) (t : ℝ) : Set (I → ℝ) :=
  {w | w ∈ Set.Icc 0 p ∧ ∑ i, w i = t}
noncomputable def cost (x w : I → ℝ) (t : ℝ) := (∑ i, w i * x i) / t
noncomputable def risk (p : I → ℝ) (t : ℝ) (x : I → ℝ) :=
  sInf ((fun w => cost x w t) '' feasible p t)
structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  one : ∑ i, p i = 1

theorem attain (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (x : I → ℝ) :
    ∃ w ∈ feasible P.p t, risk P.p t x = cost x w t ∧
      ∀ v ∈ feasible P.p t, cost x w t ≤ cost x v t := by
  have ne : (feasible P.p t).Nonempty := by
    refine ⟨fun i => t * P.p i, ⟨fun i => mul_nonneg ht.le (P.pos i),
      fun i => mul_le_of_le_one_left (P.pos i) hu⟩, ?_⟩
    rw [← Finset.mul_sum,P.one,mul_one]
  have comp : IsCompact (feasible P.p t) := by
    change IsCompact (Set.Icc (0 : I → ℝ) P.p ∩ {w | ∑ i, w i = t})
    apply isCompact_Icc.inter_right
    exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have cont : Continuous (fun w => cost x w t) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).div_const _
  obtain ⟨w,hw,h⟩ := comp.exists_isMinOn ne cont.continuousOn
  refine ⟨w,hw,?_,fun v hv => h hv⟩
  exact IsLeast.csInf_eq ⟨⟨w,hw,rfl⟩,by rintro _ ⟨v,hv,rfl⟩; exact h hv⟩
end Tail

namespace Tail
variable {I : Type} [Fintype I]
theorem mono (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (x y : I → ℝ) (h : ∀ i, x i ≤ y i) : risk P.p t x ≤ risk P.p t y := by
  obtain ⟨w,hw,ew,mw⟩ := attain P t ht hu x
  obtain ⟨v,hv,ev,_⟩ := attain P t ht hu y
  rw [ew,ev]
  exact (mw v hv).trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (hv.1.1 i)) ht.le)

structure Support (I : Type) where
  S : I → Set ℝ
  l : I → ℝ
  u : I → ℝ
  low : ∀ i, IsLeast (S i) (l i)
  high : ∀ i, IsGreatest (S i) (u i)

def widths (A B : Support I) (F : (I → ℝ) → (I → ℝ) → ℝ) :=
  {d | ∃ x y, (∀ i, x i ∈ A.S i) ∧ (∀ i, y i ∈ B.S i) ∧ d = F x y}

omit [Fintype I] in
theorem envelope (A B : Support I) (F : (I → ℝ) → (I → ℝ) → ℝ)
    (h : ∀ x y z w, (∀ i, x i ≤ z i) → (∀ i, w i ≤ y i) → F x y ≤ F z w) :
    IsLeast (widths A B F) (F A.l B.u) ∧ IsGreatest (widths A B F) (F A.u B.l) ∧
    ∀ a b, (∀ d ∈ widths A B F, a ≤ d ∧ d ≤ b) → F A.u B.l - F A.l B.u ≤ b-a := by
  have lo : F A.l B.u ∈ widths A B F :=
    ⟨_,_,fun i => (A.low i).1,fun i => (B.high i).1,rfl⟩
  have hi : F A.u B.l ∈ widths A B F :=
    ⟨_,_,fun i => (A.high i).1,fun i => (B.low i).1,rfl⟩
  refine ⟨⟨lo,?_⟩,⟨hi,?_⟩,fun a b hab => sub_le_sub (hab _ hi).2 (hab _ lo).1⟩
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    exact h _ _ _ _ (fun i => (A.low i).2 (hx i)) (fun i => (B.high i).2 (hy i))
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    exact h _ _ _ _ (fun i => (A.high i).2 (hx i)) (fun i => (B.low i).2 (hy i))

noncomputable def effect (P : Law I) (t : ℝ) (joint : Bool) (x y : I → ℝ) :=
  if joint then risk P.p t (fun i => x i - y i) else risk P.p t x - risk P.p t y

theorem sharp (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (joint : Bool)
    (A B : Support I) :
    let F := effect P t joint
    IsLeast (widths A B F) (F A.l B.u) ∧ IsGreatest (widths A B F) (F A.u B.l) ∧
    ∀ a b, (∀ d ∈ widths A B F, a ≤ d ∧ d ≤ b) → F A.u B.l - F A.l B.u ≤ b-a := by
  apply envelope
  intro x y z w hx hy
  unfold effect
  split
  · exact mono P t ht hu _ _ fun i => sub_le_sub (hx i) (hy i)
  · exact sub_le_sub (mono P t ht hu _ _ hx) (mono P t ht hu _ _ hy)
#print axioms sharp
end Tail

namespace Tail
variable {I : Type} [Fintype I]
theorem modulus (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (x y : I → ℝ) (h : ∀ i, x i ≤ y i) (D : ℝ) (hd : ∀ i, y i - x i ≤ D) :
    risk P.p t y - risk P.p t x ≤
      min D ((∑ i, P.p i * (y i - x i)) / t) := by
  obtain ⟨w,hw,ew,_⟩ := attain P t ht hu x
  obtain ⟨v,_,ev,mv⟩ := attain P t ht hu y
  rw [ew,ev]
  apply le_trans (sub_le_sub (mv w hw) (le_refl _))
  unfold cost
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine le_min ((div_le_iff₀ ht).mpr ?_) (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw.1.2 i)
      (sub_nonneg.mpr (h i))) ht.le)
  calc
    _ ≤ ∑ i, w i * D := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hd i) (hw.1.1 i)
    _ = D * t := by rw [← Finset.sum_mul, hw.2, mul_comm]
#print axioms modulus
end Tail
namespace Tail
variable {I : Type} [Fintype I]
theorem superadd (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (x y : I → ℝ) :
    risk P.p t x + risk P.p t y ≤ risk P.p t (x+y) := by
  obtain ⟨a,_,ea,ha⟩ := attain P t ht hu x
  obtain ⟨b,_,eb,hb⟩ := attain P t ht hu y
  obtain ⟨c,hc,ec,_⟩ := attain P t ht hu (x+y)
  rw [ea,eb,ec]
  apply le_trans (add_le_add (ha c hc) (hb c hc))
  simp only [cost,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div,le_refl]

theorem zeroRisk (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) :
    risk P.p t 0 = 0 := by
  obtain ⟨w,_,e,_⟩ := attain P t ht hu 0
  simp [e,cost]

noncomputable def spread (P : Law I) (t : ℝ) (x d : I → ℝ) :=
  risk P.p t (x+d) - risk P.p t x

theorem locations (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (d : I → ℝ) :
    IsLeast (Set.range (fun x => spread P t x d)) (risk P.p t d) ∧
    IsGreatest (Set.range (fun x => spread P t x d)) (-risk P.p t (-d)) := by
  have hz := zeroRisk P t ht hu
  refine ⟨⟨⟨0,by simp [spread,hz]⟩,?_⟩,⟨⟨-d,by simp [spread,hz]⟩,?_⟩⟩
  · rintro _ ⟨x,rfl⟩
    unfold spread
    linarith [superadd P t ht hu x d]
  · rintro _ ⟨x,rfl⟩
    have h := superadd P t ht hu (x+d) (-d)
    rw [add_neg_cancel_right] at h
    unfold spread
    linarith

theorem sparse (P : Law Bool) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (D : ℝ) (hd : 0 ≤ D) :
    let d := (fun i : Bool => if i then D else 0);
    -risk P.p t (-d) = min D (P.p true * D / t) := by
  intro d
  let m := min t (P.p true)
  let w := fun i : Bool => if i then m else t-m
  have h1 := P.one
  rw [Fintype.sum_bool] at h1
  have hw : w ∈ feasible P.p t := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      cases i
      · exact sub_nonneg.mpr (min_le_left _ _)
      · exact le_min ht.le (P.pos true)
    · intro i
      cases i
      · change t - min t (P.p true) ≤ P.p false
        rcases le_total t (P.p true) with h|h
        · rw [min_eq_left h,sub_self]; exact P.pos false
        · rw [min_eq_right h]; linarith
      · exact min_le_right _ _
    · simp [w]
  obtain ⟨v,hv,ev,hmin⟩ := attain P t ht hu (-d)
  have hsum := hv.2
  rw [Fintype.sum_bool] at hsum
  have hv0 : 0 ≤ v false := hv.1.1 false
  have hv1 : v true ≤ m := le_min (by linarith) (hv.1.2 true)
  have e : cost (-d) v t = cost (-d) w t := by
    apply le_antisymm (hmin w hw)
    simp [cost,d,w]
    exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right hv1 hd)) ht.le
  rw [ev,e]
  simp [cost,d,w,m]
  rw [neg_div,neg_neg]
  rcases le_total t (P.p true) with h|h
  · rw [min_eq_left h,min_eq_left ((le_div_iff₀ ht).mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h hd)),mul_comm,mul_div_cancel_right₀ _ ht.ne']
  · rw [min_eq_right h,min_eq_right ((div_le_iff₀ ht).mpr (by rw [mul_comm D]; exact mul_le_mul_of_nonneg_right h hd))]
#print axioms locations
#print axioms sparse
end Tail

namespace Tail
variable {I : Type} [Fintype I]
noncomputable def width (P : Law I) (t : ℝ) (joint : Bool) (d e x y : I → ℝ) :=
  effect P t joint (x+d) y - effect P t joint x (y+e)

theorem geometry (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (joint : Bool) (d e : I → ℝ) :
    let R := fun z => risk P.p t z
    let S := {r | ∃ x y, r = width P t joint d e x y}
    IsLeast S (if joint then R (d+e) else R d + R e) ∧
    IsGreatest S (if joint then -R (-(d+e)) else -R (-d) + -R (-e)) := by
  have hz := zeroRisk P t ht hu
  have bounds (a b : I → ℝ) :
      risk P.p t b ≤ spread P t a b ∧ spread P t a b ≤ -risk P.p t (-b) :=
    ⟨(locations P t ht hu b).1.2 ⟨a,rfl⟩,(locations P t ht hu b).2.2 ⟨a,rfl⟩⟩
  cases joint
  · have eq (x y : I → ℝ) : width P t false d e x y = spread P t x d + spread P t y e := by
      simp only [width,effect,spread,Bool.false_eq_true,ite_false]
      ring
    refine ⟨⟨⟨0,0,by simp [eq,spread,hz]⟩,?_⟩,⟨⟨-d,-e,by simp [eq,spread,hz]⟩,?_⟩⟩
    · rintro _ ⟨x,y,rfl⟩
      rw [eq]
      exact add_le_add (bounds x d).1 (bounds y e).1
    · rintro _ ⟨x,y,rfl⟩
      rw [eq]
      exact add_le_add (bounds x d).2 (bounds y e).2
  · have eq (x y : I → ℝ) : width P t true d e x y = spread P t (x-(y+e)) (d+e) := by
      have a : x-(y+e)+(d+e) = x+d-y := by abel
      rw [spread,a]
      rfl
    refine ⟨⟨⟨0,-e,by simp [eq,spread,hz]⟩,?_⟩,
      ⟨⟨-(d+e),-e,by simp [eq,spread,hz]⟩,?_⟩⟩
    · rintro _ ⟨x,y,rfl⟩
      rw [eq]
      exact (bounds _ _).1
    · rintro _ ⟨x,y,rfl⟩
      rw [eq]
      exact (bounds _ _).2
#print axioms geometry
end Tail
