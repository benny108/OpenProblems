import Design344
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Honest
open Real
noncomputable section
variable {D I J : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def atom (k : I) (a : ℝ) (i : I) := if i=k then a else 0
lemma pointL (k : I) (f : I → ℝ) : L (atom k 1) f = f k := by
  simp [L,atom,ite_mul]
omit [DecidableEq J] in
lemma pointBound (k : I) (x : J → I) (f : I → ℝ) (h : |f k| ≤ 1) :
    (1+counts x k)*(ratio (atom k 1) (counts x) f)^2 ≤ 1 := by
  have b := pos (countPos x) f
  have t : counts x k * f k * f k ≤ inner (counts x) f f := by
    apply Finset.single_le_sum _ (Finset.mem_univ k)
    intro i _
    rw [mul_assoc]
    exact mul_nonneg (countPos _ _) (mul_self_nonneg _)
  unfold ratio
  rw [pointL,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  obtain ⟨u,v⟩ := abs_le.mp h
  nlinarith [sq_nonneg (inner (counts x) f f)]
lemma scaleBound (N R m : ℝ) (n : 0 ≤ N) (r : 0 ≤ R) (b : (1+N)*R^2 ≤ 1) (p : 0 ≤ m) :
    2*√(1+m)*R ≤ 3 + (N-m)^2/(1+m) := by
  have s := Real.sqrt_nonneg (1+m)
  have t := Real.sq_sqrt (by linarith : 0 ≤ 1+m)
  have u := Real.sq_sqrt (by linarith : 0 ≤ 1+N)
  have v : √(1+N)*R ≤ 1 := by
    have k : (√(1+N)*R)^2 ≤ 1 := by rw [mul_pow,u];exact b
    nlinarith
  have w : R ≤ 1 := by nlinarith [mul_nonneg n (sq_nonneg R)]
  by_cases c : m ≤ N
  · have l := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show 1+m ≤ 1+N by linarith)) r
    linarith [show 0 ≤ (N-m)^2/(1+m) by positivity]
  have z : √(1+N) ≤ √(1+m) := Real.sqrt_le_sqrt (by linarith)
  have a : (√(1+m)-√(1+N))*√(1+m) ≤ m-N := by
    nlinarith [mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg (1+N))]
  have d : 2*(√(1+m)-√(1+N)) ≤ 1+(N-m)^2/(1+m) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (m-N-√(1+m)),mul_le_mul_of_nonneg_right a s,
      congrArg (fun y : ℝ => (√(1+m)-√(1+N))*y) t]
  nlinarith [mul_le_mul_of_nonneg_left w (sub_nonneg.mpr z)]
def score (x : J → I) (k : I) (y : J → ℝ) := ∑ j, atom k 1 (x j)*y j
def endpoint (x : J → I) (k : I) (y : J → ℝ) (s : ℝ) :=
  (score x k y + s*(1+√(20*counts x k)))/(1+counts x k)
variable {Ω : Type} [Fintype Ω]
theorem direct {x : J → I} {g : I → ℝ} {p : Ω → ℝ} {Y : Ω → J → ℝ}
    (T : Trial x g p Y) (k : I) (h : |g k| ≤ 1) :
    miss p (g k) (fun o => endpoint x k (Y o) (-1)) (fun o => endpoint x k (Y o) 1) ≤ 1/20 := by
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
  let bad := fun o => if g k ∈ Set.Icc (endpoint x k (Y o) (-1)) (endpoint x k (Y o) 1)
    then (0:ℝ) else p o
  have b (o : Ω) (z : F o ^ 2 ≤ 20*N) : bad o = 0 := by
    have w := Real.sq_sqrt (show 0 ≤ 20*N by positivity)
    have r := Real.sqrt_nonneg (20*N)
    have l : -√(20*N) ≤ F o := by nlinarith
    have u : F o ≤ √(20*N) := by nlinarith
    obtain ⟨a,c⟩ := abs_le.mp h
    unfold bad
    apply ite_eq_left
    change (_ / (1+N) ≤ g k) ∧ (g k ≤ _ / (1+N))
    rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    unfold N at *
    constructor <;> linarith [E o]
  have t (o : Ω) : bad o * (20*N) ≤ p o * F o ^ 2 := by
    by_cases z : F o ^ 2 ≤ 20*N
    · rw [b o z,zero_mul];exact mul_nonneg (T.nonneg _) (sq_nonneg _)
    unfold bad
    split
    · rw [zero_mul];exact mul_nonneg (T.nonneg _) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (le_of_not_ge z) (T.nonneg _)
  change (∑ o, bad o) ≤ 1/20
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
  apply le_of_mul_le_mul_right _ (show 0 < 20*N by positivity)
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun o _ => t o).trans (v.trans (by linarith))
#print axioms Honest.direct
def radius (n : ℝ) := (1+√(20*n))/(1+n)
lemma radiusBound (n : ℝ) (h : 0 ≤ n) : (1+n)*(radius n/5)^2 ≤ 1 := by
  unfold radius
  rw [div_div,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have s := Real.sq_sqrt (by positivity : 0 ≤ 20*n)
  have t : (1+√(20*n))^2 ≤ 25*(1+n) := by
    nlinarith [sq_nonneg (√(20*n)-4)]
  nlinarith [mul_le_mul_of_nonneg_left t (show 0 ≤ 1+n by positivity)]
theorem expectedRadius (p N : D → ℝ) (m : ℝ) (h : 0 ≤ m)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ N i)
    (v : ∑ i, p i * (N i-m)^2 ≤ m) :
    ∑ i, p i * radius (N i) ≤ 10 / √(1+m) := by
  have t (i : D) := mul_le_mul_of_nonneg_left
    (scaleBound _ _ _ (hn i) (show 0 ≤ radius (N i)/5 by unfold radius; have := hn i; positivity)
      (radiusBound _ (hn i)) h) (hp i)
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i)
  have b : (∑ i, p i * (N i-m)^2)/(1+m) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)];linarith
  have eq (i : D) : p i*(2*√(1+m)*(radius (N i)/5)) =
      (p i*radius (N i))*(2*√(1+m)/5) := by ring
  simp_rw [eq,mul_add,← mul_div_assoc,div_eq_mul_inv] at a
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,sp,← Finset.sum_mul] at a
  rw [le_div_iff₀ (by positivity)]
  rw [div_eq_mul_inv] at b
  linarith
#print axioms Honest.expectedRadius
