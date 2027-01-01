import Match347
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Honest
open Real
noncomputable section
variable {D I J : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def armEnd (x : J → I) (k : I) (y : J → ℝ) (s : ℝ) :=
  (score x k y + s*(1+√(40*counts x k)))/(1+counts x k)
variable {Ω : Type} [Fintype Ω]
theorem armDirect {x : J → I} {g : I → ℝ} {p : Ω → ℝ} {Y : Ω → J → ℝ}
    (T : Trial x g p Y) (k : I) (h : |g k| ≤ 1) :
    miss p (g k) (fun o => armEnd x k (Y o) (-1)) (fun o => armEnd x k (Y o) 1) ≤ 1/40 := by
  let N := counts x k
  have n : 0 ≤ N := countPos _ _
  have v := variance T (atom k 1)
  have m (b : I → ℝ) : inner (counts x) (atom k 1) b = N*b k := by
    simp [inner,atom,mul_ite,ite_mul,N]
  rw [m,show atom k 1 k = 1 by simp [atom],mul_one] at v
  let F := fluct x g (atom k 1) Y
  have E (o : Ω) : F o = score x k (Y o) - N*g k := by
    rw [← m,collapse]
    simp only [F,fluct,score,noise,mul_sub,Finset.sum_sub_distrib]
  let bad := fun o => if g k ∈ Set.Icc (armEnd x k (Y o) (-1)) (armEnd x k (Y o) 1)
    then (0:ℝ) else p o
  have b (o : Ω) (z : F o ^ 2 ≤ 40*N) : bad o = 0 := by
    have w := Real.sq_sqrt (show 0 ≤ 40*N by positivity)
    have r := Real.sqrt_nonneg (40*N)
    have l : -√(40*N) ≤ F o := by nlinarith
    have u : F o ≤ √(40*N) := by nlinarith
    obtain ⟨a,c⟩ := abs_le.mp h
    unfold bad
    apply ite_eq_left
    change (_ / (1+N) ≤ g k) ∧ (g k ≤ _ / (1+N))
    rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    unfold N at *
    constructor <;> linarith [E o]
  have t (o : Ω) : bad o * (40*N) ≤ p o * F o ^ 2 := by
    by_cases z : F o ^ 2 ≤ 40*N
    · rw [b o z,zero_mul];exact mul_nonneg (T.nonneg _) (sq_nonneg _)
    unfold bad
    split
    · rw [zero_mul];exact mul_nonneg (T.nonneg _) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (le_of_not_ge z) (T.nonneg _)
  change (∑ o, bad o) ≤ 1/40
  rcases n.eq_or_lt with z|z
  · have q (o : Ω) : bad o = 0 := by
      have y := Finset.single_le_sum (f:=fun i => p i * F i ^ 2)
        (fun i _ => mul_nonneg (T.nonneg _) (sq_nonneg _)) (Finset.mem_univ o)
      have j : p o * F o ^ 2 ≤ N := y.trans v
      rcases (T.nonneg o).eq_or_lt with a|a
      · simp [bad,← a]
      apply b
      by_contra! l
      nlinarith [mul_pos a (show 0 < F o ^ 2 by linarith)]
    simp [q]
  apply le_of_mul_le_mul_right _ (show 0 < 40*N by positivity)
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun o _ => t o).trans (v.trans (by linarith))
def contrastEnd (x : J → I) (a b : I) (y : J → ℝ) (s : ℝ) :=
  (armEnd x a y s - armEnd x b y (-s))/2
theorem contrastCoverage {x : J → I} {g : I → ℝ} {p : Ω → ℝ} {Y : Ω → J → ℝ}
    (T : Trial x g p Y) (a b : I) (ha : |g a| ≤ 1) (hb : |g b| ≤ 1) :
    miss p ((g a-g b)/2) (fun o => contrastEnd x a b (Y o) (-1))
      (fun o => contrastEnd x a b (Y o) 1) ≤ 1/20 := by
  have h := add_le_add (armDirect T a ha) (armDirect T b hb)
  refine le_trans ?_ (h.trans (by norm_num : (1:ℝ)/40+1/40 ≤ 1/20))
  unfold miss
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro o _
  simp only [contrastEnd,neg_neg]
  split
  · exact add_nonneg (by split;exact le_rfl;exact T.nonneg _) (by split;exact le_rfl;exact T.nonneg _)
  · rename_i bad
    split
    · rename_i u
      split
      · rename_i v
        exfalso
        apply bad
        constructor <;> linarith [u.1,u.2,v.1,v.2]
      · simp
    · split <;> linarith [T.nonneg o]
def half (n : ℝ) := (1+√(40*n))/(1+n)
lemma half_le (n : ℝ) (h : 0 ≤ n) : half n ≤ 2*radius n := by
  unfold half radius
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have t := Real.sq_sqrt (by positivity : 0 ≤ 40*n)
  have u := Real.sq_sqrt (by positivity : 0 ≤ 20*n)
  nlinarith [Real.sqrt_nonneg (20*n)]
omit [Fintype I] [DecidableEq J] in
lemma span (x : J → I) (a b : I) (y : J → ℝ) :
    contrastEnd x a b y 1 - contrastEnd x a b y (-1) = half (counts x a)+half (counts x b) := by
  unfold contrastEnd armEnd half
  ring
#print axioms Honest.contrastCoverage
