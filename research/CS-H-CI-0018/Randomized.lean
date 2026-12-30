import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
namespace Clip
noncomputable section
variable {Ω : Type} [Fintype Ω] {n : ℕ}
def draws (n : ℕ) (p : Ω → ℝ) (x : Fin n → Ω) := ∏ i, p (x i)
theorem moment2 (p f : Ω → ℝ) (one : ∑ o, p o = 1)
    (zero : ∑ o, p o * f o = 0) (i j : Fin n) :
    ∑ x, draws n p x * (f (x i) * f (x j)) =
      if i=j then ∑ o, p o * (f o)^2 else 0 := by
  let g := fun k (o : Ω) => p o * ((if k = i then f o else 1) * (if k = j then f o else 1))
  have eq (x : Fin n → Ω) : ∏ k, g k (x k) = draws n p x * (f (x i)*f (x j)) := by
    simp only [g,Finset.prod_mul_distrib,draws];simp
  simp_rw [← eq]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Ω) g]
  split
  · rename_i e
    subst j
    rw [Finset.prod_eq_single i]
    · simp [g,sq]
    · intro k _ hk
      simp [g,hk,one]
    · simp
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,h,zero])
end
end Clip
-- Bin Huang, ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace SharpATE
open Set Filter Topology
theorem cross (b db : ℝ → ℝ) (h : ∀ t, HasDerivAt b (db t) t) (s : ℝ) (hs : 0 < s) :
    ∃ t ∈ Icc (-1 : ℝ) 1, 0 ≤ (1-t^2)*db t - s*t*b t := by
  by_contra! bad
  have l := bad (-1) (by constructor <;> norm_num)
  have r := bad 1 (by constructor <;> norm_num)
  have bl : b (-1) < 0 := by
    by_contra! e
    nlinarith [mul_nonneg hs.le e]
  have br : 0 < b 1 := by
    by_contra! e
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le e]
  have cont : Continuous b := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have cp : IsCompact (Icc (-1 : ℝ) 1 ∩ {t | b t ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le cont continuous_const)
  obtain ⟨t,⟨ti,bt⟩,last⟩ := cp.exists_isGreatest ⟨-1,⟨le_rfl,by norm_num⟩,bl.le⟩
  change b t ≤ 0 at bt
  have tu : t < 1 := lt_of_le_of_ne ti.2 (by intro e;rw [e] at bt;linarith)
  have bz : b t = 0 := by
    obtain ⟨y,yi,by0⟩ := intermediate_value_Icc tu.le cont.continuousOn
      (show (0:ℝ) ∈ Icc (b t) (b 1) from ⟨bt,br.le⟩)
    have eq := le_antisymm (last ⟨⟨ti.1.trans yi.1,yi.2⟩,by0.le⟩) yi.1
    exact eq ▸ by0
  have z := bad t ti
  rw [bz,mul_zero,sub_zero] at z
  have neg : db t < 0 := by
    by_contra! e
    exact z.not_ge (mul_nonneg (by nlinarith [ti.1]) e)
  have a := (h t).tendsto_slope_zero_right.eventually (gt_mem_nhds neg)
  have k : ∀ᶠ u in 𝓝[>] (0:ℝ), u < 1-t :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  obtain ⟨u,hu,uk,up⟩ := (a.and (k.and self_mem_nhdsWithin)).exists
  change 0 < u at up
  simp only [smul_eq_mul,bz,sub_zero] at hu
  have bu : b (t+u) ≤ 0 := by
    by_contra! e
    exact hu.not_ge (mul_nonneg (inv_pos.mpr up).le e.le)
  have endpt : t+u ≤ t := last ⟨⟨by linarith [ti.1],by linarith⟩,bu⟩
  linarith
end SharpATE
namespace SharpATE
noncomputable section
variable {n : ℕ}
abbrev Cell := Bool × Bool
def score (x : Cell) : ℝ := if x.1 = x.2 then 1 else -1
def mass (x : Cell) (t : ℝ) := (1+score x*t)/4
def P (x : Fin n → Cell) (t : ℝ) := ∏ i, mass (x i) t
def D (x : Fin n → Cell) (t : ℝ) :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, mass (x j) t) * (score (x i)/4)
theorem diff (x : Fin n → Cell) (t : ℝ) : HasDerivAt (P x) (D x t) t := by
  have deriv (i : Fin n) (_ : i ∈ Finset.univ) : HasDerivAt (mass (x i)) (score (x i)/4) t := by
    unfold mass; simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (score (x i))).const_add 1).div_const 4
  exact HasDerivAt.fun_finsetProd deriv
theorem stein (x : Fin n → Cell) (t : ℝ) :
    (1-t^2)*D x t = P x t*((∑ i, score (x i))-n*t) := by
  have a : (∑ i, (score (x i)-t)) = (∑ i, score (x i))-n*t := by
    simp [Finset.sum_sub_distrib]
  rw [← a,D,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold P
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  unfold mass score
  split <;> ring
end
end SharpATE
namespace SharpATE
open Set
theorem certificate {n : ℕ} (s : ℝ) (hs : 0 < s) (f : (Fin n → Cell) → ℝ) :
    ∃ t ∈ Icc (-1 : ℝ) 1, 0 ≤ ∑ x, P x t * f x * ((∑ i, score (x i))-(n+s)*t) := by
  let b (t : ℝ) := ∑ x, P x t * f x
  let db (t : ℝ) := ∑ x, D x t * f x
  have h (t : ℝ) : HasDerivAt b (db t) t :=
    HasDerivAt.fun_sum fun x _ => (diff x t).mul_const (f x)
  obtain ⟨t,ht,hz⟩ := cross b db h s hs
  refine ⟨t,ht,hz.trans_eq ?_⟩
  unfold b db
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc,stein]
  ring
end SharpATE
namespace SharpATE
open Clip Real
noncomputable section
variable {Ω : Type} [Fintype Ω] {n : ℕ}
def estimate (z : Ω → ℝ) (x : Fin n → Ω) := (∑ i, z (x i)) / (n+√n)
def constantRisk (n : ℕ) := 1/(1+√n)^2
theorem exactRisk (p z : Ω → ℝ) (t : ℝ) (one : ∑ o, p o = 1)
    (avg : ∑ o, p o * z o = t) (hn : 0 < n) :
    ∑ x, draws n p x * (estimate z x-t)^2 =
    (∑ o, p o * (z o)^2) * constantRisk n := by
  let f := fun o => z o-t
  let S := fun x : Fin n → Ω => ∑ i, f (x i)
  have zero : ∑ o, p o * f o = 0 := by
    simp only [f,mul_sub,Finset.sum_sub_distrib,avg,← Finset.sum_mul,one,one_mul,sub_self]
  have prob : ∑ x, draws n p x = 1 := by
    simpa only [draws,one,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Ω) (fun _ => p)).symm
  have lin : ∑ x, draws n p x * S x = 0 := by
    simp only [S,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    let g := fun k (o : Ω) => p o * (if k = i then f o else 1)
    have eq (x : Fin n → Ω) : ∏ k, g k (x k) = draws n p x * f (x i) := by
      simp only [g,Finset.prod_mul_distrib,draws];simp
    simp_rw [← eq]
    rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Ω) g]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,zero])
  have quad : ∑ x, draws n p x * (S x)^2 = n * ∑ o, p o * (f o)^2 := by
    have eq (x : Fin n → Ω) : draws n p x * (S x)^2 =
        ∑ i, ∑ j, draws n p x * (f (x i)*f (x j)) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul,S,sq]
    simp_rw [eq]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    simp [moment2 p f one zero]
  have v : ∑ o, p o * (f o)^2 = (∑ o, p o * (z o)^2)-t^2 := by
    have eq (o : Ω) : p o * (f o)^2 = p o * (z o)^2 - p o*z o*(2*t)+p o*t^2 := by
      unfold f;ring
    simp_rw [eq]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,avg,one]
    ring
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have rt := Real.sq_sqrt np.le
  have eq (x : Fin n → Ω) : draws n p x * (estimate z x-t)^2 =
      (draws n p x*(S x)^2 - draws n p x*S x*(2*√n*t) +
      draws n p x*((√n)^2*t^2))/(n+√n)^2 := by
    simp only [estimate,S,f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  simp_rw [eq]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.sum_mul,lin,prob,quad,v,rt,show ((n:ℝ)+√n)^2 = n*(1+√n)^2 by
      rw [show (n:ℝ)+√n = √n*(1+√n) by nlinarith,mul_pow,rt]]
  unfold constantRisk
  field_simp
  ring
end
end SharpATE
namespace SharpATE
open Real Set
theorem lower (n : ℕ) (hn : 0 < n) (g : (Fin n → Cell) → ℝ) :
    ∃ t ∈ Icc (-1 : ℝ) 1, constantRisk n ≤ ∑ x, P x t * (g x-t)^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let f := fun x => g x - estimate score x
  obtain ⟨t,ht,h⟩ := certificate (√n) (by positivity) f
  refine ⟨t,ht,?_⟩
  let p := fun o => mass o t
  have one : ∑ o, p o = 1 := by
    simp [p,mass,score,Fintype.sum_prod_type];ring
  have avg : ∑ o, p o * score o = t := by
    simp [p,mass,score,Fintype.sum_prod_type];ring
  have sec : ∑ o, p o * (score o)^2 = 1 := by
    simp [p,mass,score,Fintype.sum_prod_type];ring
  have eq := exactRisk p score t one avg hn
  rw [sec,one_mul] at eq
  have k (x : Fin n → Cell) : P x t * (g x-t)^2 =
      Clip.draws n p x * (estimate score x-t)^2 +
      P x t * f x * ((∑ i, score (x i))-(n+√n)*t) * (2/(n+√n)) + P x t*(f x)^2 := by
    change P x t * _ = P x t * _ + _ + _
    unfold f estimate
    field_simp
    ring
  simp_rw [k]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,eq,← Finset.sum_mul]
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg h (by positivity))) ?_
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (sq_nonneg _)
  apply Finset.prod_nonneg
  intro i _
  unfold mass score
  split <;> linarith [ht.1,ht.2]
end SharpATE
namespace SharpATE
open Clip
noncomputable section
variable {Ω : Type} [Fintype Ω]
def arm (a : Ω → Bool) (o : Ω) : ℝ := if a o then 1 else -1
def signal (a : Ω → Bool) (y : Ω → ℝ) (o : Ω) := arm a o * (2*y o-1)
def ate (p : Ω → ℝ) (a : Ω → Bool) (y : Ω → ℝ) :=
  2 * ∑ o, p o * (arm a o * y o)
def trial (p : Ω → ℝ) (a : Ω → Bool) (y : Ω → ℝ) :=
  (∀ o, 0 ≤ p o) ∧ ∑ o, p o = 1 ∧ (∑ o, p o * arm a o) = 0 ∧
  ∀ o, 0 ≤ y o ∧ y o ≤ 1
theorem upper (a : Ω → Bool) (y p : Ω → ℝ) (h : trial p a y) (n : ℕ) (hn : 0 < n) :
    ∑ x, draws n p x * (estimate (signal a y) x-ate p a y)^2 ≤ constantRisk n := by
  obtain ⟨nn,one,fair,bound⟩ := h
  have avg : ∑ o, p o * signal a y o = ate p a y := by
    have k (o : Ω) : p o * signal a y o = 2*(p o*(arm a o*y o))-p o*arm a o := by
      unfold signal;ring
    simp_rw [k]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,fair,sub_zero];rfl
  rw [exactRisk p _ _ one avg hn]
  apply mul_le_of_le_one_left (by unfold constantRisk;positivity)
  rw [← one]
  apply Finset.sum_le_sum
  intro o _
  apply mul_le_of_le_one_right (nn o)
  obtain ⟨lo,hi⟩ := bound o
  unfold signal arm
  split <;> nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
def outcome (x : Cell) : ℝ := if x.2 then 1 else 0
theorem least (n : ℕ) (hn : 0 < n) (g : (Fin n → Cell) → ℝ) :
    ∃ p, trial p Prod.fst outcome ∧ constantRisk n ≤
      ∑ x, draws n p x * (g x-ate p Prod.fst outcome)^2 := by
  obtain ⟨t,ht,k⟩ := lower n hn g
  let p := fun o => mass o t
  have e : ate p Prod.fst outcome = t := by
    simp [ate,p,mass,score,arm,outcome,Fintype.sum_prod_type];ring
  refine ⟨p,⟨?_,?_,?_,?_⟩,by rw [e];exact k⟩
  · intro o;unfold p mass score;split <;> linarith [ht.1,ht.2]
  · simp [p,mass,score,Fintype.sum_prod_type];ring
  · simp [p,mass,arm,score,Fintype.sum_prod_type];ring
  · intro o;unfold outcome;split <;> norm_num
end
end SharpATE
#print axioms SharpATE.upper
#print axioms SharpATE.least
