import Marginal350
import Mathlib.Analysis.SpecialFunctions.Log.Basic
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace StreamDR
open Real
noncomputable section
lemma logStep (z : ℝ) (h : -(1/2:ℝ) ≤ z) : z-2*z^2 ≤ log (1+z) := by
  have p : 0 < 1+z := by linarith
  have t := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at t
  have b : (1+z)⁻¹ ≤ 1-z+2*z^2 := by
    rw [inv_le_iff_one_le_mul₀ p]
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1+2*z by linarith)]
  linarith
lemma cutoff : log 40 ≤ 4 := by
  have h : log 40 ≤ log (((9:ℝ)/8)^32) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)]
variable {I : Type} [Fintype I]
lemma oneSide (z v : I → ℝ) (l : ∀ i, -(1/2:ℝ) ≤ z i)
    (b : ∀ i, (z i)^2 ≤ v i) (h : ∏ i, (1+z i) < 40) :
    ∑ i, z i ≤ 4+2*∑ i, v i := by
  have p (i : I) (_ : i ∈ Finset.univ) : 0 < 1+z i := by linarith [l i]
  have t := log_lt_log (Finset.prod_pos p) h
  rw [log_prod (fun i hi => (p i hi).ne')] at t
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => logStep _ (l i))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at u
  linarith [cutoff,Finset.sum_le_sum (s:=Finset.univ) (fun i _ => b i)]
theorem invert (a r v : I → ℝ) (t : ℝ) (p : 0 < ∑ i, r i)
    (l : ∀ i, -(1/2:ℝ) ≤ a i-r i*t) (u : ∀ i, a i-r i*t ≤ 1/2)
    (b : ∀ i, (a i-r i*t)^2 ≤ v i)
    (hp : ∏ i, (1+(a i-r i*t)) < 40) (hm : ∏ i, (1+ -(a i-r i*t)) < 40) :
    ((∑ i, a i)-(4+2*∑ i, v i))/(∑ i, r i) ≤ t ∧
    t ≤ ((∑ i, a i)+(4+2*∑ i, v i))/(∑ i, r i) := by
  have x := oneSide _ _ l b hp
  have y := oneSide (fun i => -(a i-r i*t)) v (fun i => by linarith [u i])
    (fun i => by rw [neg_sq];exact b i) hm
  rw [Finset.sum_neg_distrib] at y
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at x y
  rw [div_le_iff₀ p,le_div_iff₀ p]
  constructor <;> linarith
#print axioms StreamDR.invert
variable {S B : Type} [Fintype B]
def eitherHit (G : Game S B) : ℕ → S → ℝ → ℝ → ℝ
  | 0, _, w, v => if 40 ≤ w ∨ 40 ≤ v then 1 else 0
  | n+1, x, w, v => if 40 ≤ w ∨ 40 ≤ v then 1 else
      ∑ i, G.p x i * eitherHit G n (G.next x i)
        (w*(1+G.stake x*G.z x i)) (v*(1-G.stake x*G.z x i))
lemma paired (G : Game S B) (safe : ∀ x i, 0 ≤ 1-G.stake x*G.z x i)
    (n : ℕ) (x : S) (w v : ℝ) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    40*eitherHit G n x w v ≤ w+v := by
  induction n generalizing x w v with
  | zero =>
    rw [eitherHit]
    split
    · rename_i h;rcases h with h|h <;> linarith
    · linarith
  | succ n ih =>
    rw [eitherHit]
    split
    · rename_i h;rcases h with h|h <;> linarith
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, G.p x i * (w*(1+G.stake x*G.z x i)+v*(1-G.stake x*G.z x i)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih _ _ _ (mul_nonneg hw (G.solvent x i))
          (mul_nonneg hv (safe x i))) (G.nonneg x i)
      _ = w+v := by
        have e (i : B) : G.p x i * (w*(1+G.stake x*G.z x i)+v*(1-G.stake x*G.z x i)) =
            G.p x i*(w+v)+G.p x i*G.z x i*((w-v)*G.stake x) := by ring
        simp_rw [e,Finset.sum_add_distrib,← Finset.sum_mul,G.total,G.fair]
        ring
variable {C : Type} [Fintype C]
theorem twoSided (P : Population S B C) (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1)
    (target : ∀ x, mean P x = t) (x : S) (n : ℕ) :
    eitherHit (marginal P t ht target) n x 1 1 ≤ 1/20 := by
  have h : ∀ y i, 0 ≤ 1-(marginal P t ht target).stake y*(marginal P t ht target).z y i := by
    intro y i
    let A := P.arm i.1
    have b := A.bet y
    have d := factor _ _ _ _ _ _ (-A.s y) (A.propensity y) (A.treated y) (A.control y)
      (A.act y i.2) (A.outcome y i.2) ht (by constructor <;> linarith [b.1,b.2])
    simp only [neg_mul,← sub_eq_add_neg] at d
    simpa only [marginal,one_mul] using d
  linarith [paired _ h n x 1 1 (by norm_num) (by norm_num)]
#print axioms StreamDR.twoSided
