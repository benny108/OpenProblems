import Mod336
namespace Honest
noncomputable section
variable {I J Ω : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Ω]
def counts (x : J → I) (i : I) : ℝ := ∑ j, if x j = i then 1 else 0
omit [Fintype I] [DecidableEq J] in
lemma countPos (x : J → I) (i : I) : 0 ≤ counts x i :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num
omit [DecidableEq J] in
lemma collapse (x : J → I) (f g : I → ℝ) :
    inner (counts x) f g = ∑ j, f (x j)*g (x j) := by
  unfold inner counts
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]
def noise (x : J → I) (g : I → ℝ) (Y : Ω → J → ℝ) (o : Ω) (j : J) :=
  Y o j-g (x j)
structure Trial (x : J → I) (g : I → ℝ) (p : Ω → ℝ) (Y : Ω → J → ℝ) : Prop where
  nonneg : ∀ o, 0 ≤ p o
  total : ∑ o, p o = 1
  unbiased : ∀ j, ∑ o, p o * noise x g Y o j = 0
  cov : ∀ j k, (∑ o, p o * (noise x g Y o j * noise x g Y o k)) ≤
      if j=k then 1 else 0
  orth : ∀ j k, j ≠ k → ∑ o, p o * (noise x g Y o j * noise x g Y o k) = 0
def fluct (x : J → I) (g f : I → ℝ) (Y : Ω → J → ℝ) (o : Ω) :=
  ∑ j, f (x j)*noise x g Y o j
lemma variance {x : J → I} {g : I → ℝ} {p : Ω → ℝ} {Y : Ω → J → ℝ}
    (D : Trial x g p Y) (f : I → ℝ) :
    (∑ o, p o * (fluct x g f Y o)^2) ≤ inner (counts x) f f := by
  let z := noise x g Y
  have e (o : Ω) : p o * (fluct x g f Y o)^2 =
      ∑ j, ∑ k, f (x j)*f (x k)*(p o*(z o j*z o k)) := by
    unfold fluct
    rw [sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold z;ring
  simp_rw [e]
  rw [Finset.sum_comm,collapse]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_comm,Finset.sum_eq_single j]
  · rw [← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left (D.cov j j) (mul_self_nonneg (f (x j)))
  · intro k _ ne
    rw [← Finset.mul_sum,D.orth j k (Ne.symm ne),mul_zero]
  · simp
def center (x : J → I) (f : I → ℝ) (R : ℝ) (y : J → ℝ) :=
  2*R*∑ j, f (x j)*y j
def miss (p : Ω → ℝ) (t : ℝ) (lo hi : Ω → ℝ) :=
  ∑ o, if t ∈ Set.Icc (lo o) (hi o) then 0 else p o
theorem upper {K : Set (I → ℝ)} (C : Class K) (x : J → I) (w : I → ℝ) :
    ∃ f ∈ K, inner (counts x) f f ≤ 1 ∧
    let R := ratio w (counts x) f
    0 ≤ R ∧ R ≤ L w f ∧
    ∀ g ∈ K, ∀ (p : Ω → ℝ) (Y : Ω → J → ℝ), Trial x g p Y →
      miss p (L w g) (fun o => center x f R (Y o)-11*R)
        (fun o => center x f R (Y o)+11*R) ≤ 1/20 := by
  obtain ⟨f,hf,a,b,c,d⟩ := certificate C (countPos x) w
  refine ⟨f,hf,a,b,c,?_⟩
  intro g hg p Y D
  let R := ratio w (counts x) f
  have h := abs_le.mp (d g hg)
  have e (o : Ω) : center x f R (Y o) =
      2*R*(fluct x g f Y o + inner (counts x) f g) := by
    unfold center fluct noise
    simp only [collapse,mul_sub,Finset.sum_sub_distrib,sub_add_cancel]
  have k (o : Ω) : (if L w g ∈ Set.Icc (center x f R (Y o)-11*R)
      (center x f R (Y o)+11*R) then 0 else p o) ≤ p o * (fluct x g f Y o)^2/25 := by
    split
    · exact div_nonneg (mul_nonneg (D.nonneg o) (sq_nonneg _)) (by norm_num)
    · rename_i u
      have q : 25 ≤ (fluct x g f Y o)^2 := by
        by_contra! z
        have l : -5 ≤ fluct x g f Y o := by nlinarith [sq_nonneg (fluct x g f Y o+5)]
        have r : fluct x g f Y o ≤ 5 := by nlinarith [sq_nonneg (fluct x g f Y o-5)]
        apply u
        rw [e]
        change 0 ≤ R at b
        change -R ≤ L w g - 2*R*inner (counts x) f g ∧ _ ≤ R at h
        constructor <;> linarith only [h.1,h.2,mul_le_mul_of_nonneg_left l b,mul_le_mul_of_nonneg_left r b]
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<25)]
      exact mul_le_mul_of_nonneg_left q (D.nonneg o)
  apply (Finset.sum_le_sum (s:=Finset.univ) fun o _ => k o).trans
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  linarith [variance D f]
end
end Honest
#print axioms Honest.upper
