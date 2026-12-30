import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
-- Bin Huang, ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
noncomputable section
namespace Unconditional
open Set
open scoped Pointwise
variable {S I : Type}
def box (S : Type) := Icc (fun _ : S => (-1:ℝ)) (fun _ => (1:ℝ))
lemma origin : (0 : S → ℝ) ∈ box S :=
  ⟨fun _ => by change (-1:ℝ) ≤ 0;norm_num,fun _ => zero_le_one⟩
variable (A : I → (S → ℝ) → ℝ)
def vector (k : S → ℝ) (i : I) := A i k
def upper : Set (I → ℝ) := {v | ∃ k ∈ box S, vector A k ≤ v}
variable (c : ∀ i, Continuous (A i)) (d : ∀ i, ConvexOn ℝ (box S) (A i))
include c in
theorem closedUpper : IsClosed (upper A) := by
  have eq : upper A = (vector A '' box S) + Ici 0 := by
    ext v
    rw [Set.mem_add]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨_,⟨x,hx,rfl⟩,v-vector A x,sub_nonneg.mpr h,add_sub_cancel _ _⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,c,hc,rfl⟩
      exact ⟨x,hx,le_add_of_nonneg_right hc⟩
  rw [eq]
  exact isClosed_Ici.add_left_of_isCompact
    (isCompact_Icc.image (continuous_pi c : Continuous (vector A)))
include d in
theorem convexUpper : Convex ℝ (upper A) := by
  rintro _ ⟨x,hx,ux⟩ _ ⟨y,hy,uy⟩ a b ha hb eq
  refine ⟨a • x + b • y,convex_Icc _ _ hx hy ha hb eq,?_⟩
  intro i
  exact ((d i).2 hx hy ha hb eq).trans
    (add_le_add (mul_le_mul_of_nonneg_left (ux i) ha) (mul_le_mul_of_nonneg_left (uy i) hb))
variable [Fintype I]
theorem expansion [DecidableEq I] (f : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    f x = ∑ t, f (Pi.single t 1) * x t := by
  have e : (∑ t, x t • (Pi.single t 1 : I → ℝ)) = x := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ t, x t • (Pi.single t 1 : I → ℝ)) := congrArg f e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

include c d in
theorem separate (hn : (0 : I → ℝ) ∉ upper A) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      ∀ k, k ∈ box S → 0 < ∑ i, a i * A i k := by
  classical
  have out : (0 : I → ℝ) ∉ upper A := fun e => hn e
  obtain ⟨f,u,hb,sep⟩ := geometric_hahn_banach_point_closed
    (convexUpper A d) (closedUpper A c) out
  rw [map_zero] at hb
  let y := vector A 0
  have h := sep y ⟨_,origin,le_rfl⟩
  let w := fun i => f (Pi.single i 1)
  have sign (i : I) : 0 ≤ w i := by
    let e : I → ℝ := Pi.single i 1
    by_contra! he
    change f e < 0 at he
    let t := (u-f y)/f e
    have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr h) he
    have v : y ≤ y + t • e := by
      apply le_add_of_nonneg_right
      intro j
      simp only [Pi.smul_apply,smul_eq_mul,e,Pi.single_apply,Pi.zero_apply]
      split <;> simp [ht.le]
    have k := sep _ ⟨_,origin,v⟩
    rw [map_add,map_smul,smul_eq_mul,show t*f e = u-f y from div_mul_cancel₀ _ he.ne] at k
    linarith
  have pos : 0 < ∑ i, w i := by
    refine Finset.sum_pos' (fun i _ => sign i) ?_
    by_contra! he
    have zero (i : I) : w i = 0 := le_antisymm (he i (Finset.mem_univ i)) (sign i)
    have bad := hb.trans h
    rw [expansion] at bad
    change 0 < ∑ i, w i * y i at bad
    simp [zero] at bad
  refine ⟨fun i => w i / ∑ j, w j,fun i => div_nonneg (sign i) pos.le,?_,?_⟩
  · simp only [div_eq_mul_inv,← Finset.sum_mul,mul_inv_cancel₀ pos.ne']
  intro k hk
  have p := hb.trans (sep (vector A k) ⟨k,hk,le_rfl⟩)
  rw [expansion] at p
  simp only [div_mul_eq_mul_div]; simp only [div_eq_mul_inv,← Finset.sum_mul]
  exact mul_pos p (inv_pos.mpr pos)

end Unconditional
namespace Unconditional
open Set
variable {S Θ : Type}
theorem witnessPrior (A : Θ → (S → ℝ) → ℝ)
    (c : ∀ i, Continuous (A i)) (d : ∀ i, ConvexOn ℝ (box S) (A i))
    (bad : ¬ ∃ k ∈ box S, ∀ i, A i k ≤ 0) :
    ∃ F : Finset Θ, ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ k ∈ box S, 0 < ∑ i, w i * A i.val k := by
  classical
  let U := fun i => {k | 0 < A i k}
  have cover : box S ⊆ ⋃ i, U i := by
    intro k hk
    apply mem_iUnion.mpr
    by_contra! h
    exact bad ⟨k,hk,fun i => le_of_not_gt (h i)⟩
  obtain ⟨F,hF⟩ := (show IsCompact (box S) from isCompact_Icc).elim_finite_subcover U
    (fun i => isOpen_lt continuous_const (c i)) cover
  refine ⟨F,separate (fun i : F => A i.val) (fun i => c i.val) (fun i => d i.val) ?_⟩
  rintro ⟨k,hk,v⟩
  obtain ⟨i,hi,lt⟩ := mem_iUnion₂.mp (hF hk)
  exact (show 0 < A i k from lt).not_ge (v ⟨i,hi⟩)
#print axioms witnessPrior
end Unconditional
end
namespace Unconditional
noncomputable section
variable {S Θ : Type} [Fintype S]
structure Family (S Θ : Type) [Fintype S] where
  p : Θ → S → ℝ
  nn : ∀ i x, 0 ≤ p i x
  total : ∀ i, ∑ x, p i x = 1
  t : Θ → ℝ
  bound : ∀ i, |t i| ≤ 1
variable (M : Family S Θ)
def risk (i : Θ) (k : S → ℝ) := ∑ x, M.p i x * (k x-M.t i)^2
variable (F : Finset Θ) (w : F → ℝ)
def mass (x : S) := ∑ i, w i * M.p i.val x
def num (x : S) := ∑ i, w i * M.p i.val x * M.t i.val
def post (x : S) := num M F w x / mass M F w x
lemma sandwich (h : ∀ i, 0 ≤ w i) (x : S) : |num M F w x| ≤ mass M F w x := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  have nn := mul_nonneg (h i) (M.nn i.val x)
  rw [abs_mul,abs_of_nonneg nn]
  exact mul_le_of_le_one_right nn (M.bound i.val)
lemma postBox (h : ∀ i, 0 ≤ w i) : post M F w ∈ box S := by
  have k (x : S) : |post M F w x| ≤ 1 := by
    by_cases z : mass M F w x = 0
    · simp [post,z]
    rw [post,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr z)).mpr (by rw [one_mul];exact (sandwich M F w h x).trans (le_abs_self _))
  exact ⟨fun x => (abs_le.mp (k x)).1,fun x => (abs_le.mp (k x)).2⟩
theorem optimal (h : ∀ i, 0 ≤ w i) (k : S → ℝ) :
    ∑ i, w i * risk M i.val (post M F w) ≤ ∑ i, w i * risk M i.val k := by
  simp only [risk,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i : F) (x : S) => w i * (M.p i.val x * (k x - M.t i.val)^2))]
  apply Finset.sum_le_sum
  intro x _
  have eq (v : ℝ) : ∑ i, w i * (M.p i.val x * (v - M.t i.val)^2) =
      mass M F w x*v^2 - num M F w x*(2*v) + ∑ i, w i * M.p i.val x * M.t i.val^2 := by
    unfold mass num
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq,eq]
  have hn := sandwich M F w h x
  have hm := (abs_nonneg _).trans hn
  have e : mass M F w x * post M F w x = num M F w x := by
    by_cases z : mass M F w x = 0
    · rw [z,zero_mul];exact (abs_nonpos_iff.mp (hn.trans z.le)).symm
    exact mul_div_cancel₀ _ z
  rw [← e]
  nlinarith [mul_nonneg hm (sq_nonneg (k x-post M F w x))]
end
end Unconditional
namespace Unconditional
variable {S Θ : Type} [Fintype S]
theorem sharp (M : Family S Θ) (r : ℝ) :
    (∃ k : S → ℝ, ∀ i, risk M i k ≤ r) ↔
    (∀ (F : Finset Θ) (w : F → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∑ i, w i * risk M i.val (post M F w) ≤ r) := by
  constructor
  · rintro ⟨k,h⟩ F w hw one
    apply (optimal M F w hw k).trans
    calc
      _ ≤ ∑ i, w i * r := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i.val) (hw i)
      _ = r := by rw [← Finset.sum_mul,one,one_mul]
  intro h
  by_contra bad
  let A := fun i k => risk M i k - r
  have c (i : Θ) : Continuous (A i) := by
    unfold A risk
    fun_prop
  have d (i : Θ) : ConvexOn ℝ (box S) (A i) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro k _ l _ a b ha hb ab
    simp only [A,risk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
    rw [show b*r = r-a*r by rw [show b = 1-a by linarith];ring]
    suffices H : risk M i (a • k + b • l) ≤ a*risk M i k + b*risk M i l by
      simp only [risk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum] at H
      linarith
    unfold risk
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show b = 1-a by linarith]
    nlinarith [mul_nonneg (mul_nonneg (M.nn i x) (mul_nonneg ha
      (show 0 ≤ 1-a by linarith))) (sq_nonneg (k x-l x))]
  obtain ⟨F,w,hw,one,hk⟩ := witnessPrior A c d (by
    rintro ⟨k,_,hk⟩
    exact bad ⟨k,fun i => sub_nonpos.mp (hk i)⟩)
  have v := hk _ (postBox M F w hw)
  simp only [A,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul] at v
  exact v.not_ge (sub_nonpos.mpr (h F w hw one))
#print axioms sharp
end Unconditional
namespace Unconditional
noncomputable section
variable {X Y Θ : Type} [Fintype X] [Fintype Y]
structure Study (X Y Θ : Type) [Fintype X] [Fintype Y] where
  y : Y → ℝ
  unit : ∀ j, 0 ≤ y j ∧ y j ≤ 1
  q : Θ → X → ℝ
  nn : ∀ i x, 0 ≤ q i x
  norm : ∀ i, ∑ x, q i x = 1
  e : Θ → X → ℝ
  overlap : ∀ i x, 0 < e i x ∧ e i x < 1
  law : Θ → X → Bool → Y → ℝ
  pos : ∀ i x a j, 0 ≤ law i x a j
  one : ∀ i x a, ∑ j, law i x a j = 1
variable (M : Study X Y Θ)
def mu (i : Θ) (x : X) (a : Bool) := ∑ j, M.law i x a j * M.y j
def ate (i : Θ) := ∑ x, M.q i x * (mu M i x true - mu M i x false)
def obs (i : Θ) (o : X × Bool × Y) :=
  M.q i o.1 * ((if o.2.1 then M.e i o.1 else 1-M.e i o.1) * M.law i o.1 o.2.1 o.2.2)
def experiment (n : ℕ) : Family (Fin n → X × Bool × Y) Θ where
  t := ate M
  p i z := ∏ l, obs M i (z l)
  nn i z := by
    apply Finset.prod_nonneg
    intro l _
    apply mul_nonneg (M.nn _ _)
    apply mul_nonneg _ (M.pos _ _ _ _)
    split
    · exact (M.overlap _ _).1.le
    · exact sub_nonneg.mpr (M.overlap _ _).2.le
  total i := by
    have one : ∑ o, obs M i o = 1 := by
      simp only [Fintype.sum_prod_type,obs,← Finset.mul_sum]
      simp [← Finset.mul_sum,M.one,M.norm]
    simpa only [one,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => X × Bool × Y) (fun _ => obs M i)).symm
  bound i := by
    have b (x : X) (a : Bool) : 0 ≤ mu M i x a ∧ mu M i x a ≤ 1 := by
      constructor
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (M.pos _ _ _ _) (M.unit _).1
      · apply le_trans _ (M.one i x a).le
        exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (M.pos _ _ _ _) (M.unit _).2
    apply le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans _ (M.norm i).le)
    apply Finset.sum_le_sum
    intro x _
    rw [abs_mul,abs_of_nonneg (M.nn i x)]
    apply mul_le_of_le_one_right (M.nn i x)
    rw [abs_le]
    constructor <;> linarith [(b x true).1,(b x true).2,(b x false).1,(b x false).2]
theorem sharpATE (n : ℕ) (r : ℝ) :
    (∃ k, ∀ i, risk (experiment M n) i k ≤ r) ↔
    (∀ (F : Finset Θ) (w : F → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∑ i, w i * risk (experiment M n) i.val (post (experiment M n) F w) ≤ r) :=
  sharp _ _
#print axioms sharpATE
end
end Unconditional
