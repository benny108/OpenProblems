import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0051. Minimax calibration under dependent proxy errors.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real
variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)
theorem total (n : ℕ) (p : S → ℝ) : ∑ x, iid n p x = (∑ i, p i)^n := by
  simpa [iid] using (Fintype.prod_sum (κ:=fun _ : Fin n => S) (fun _ i => p i)).symm
def mean (ν f : S → ℝ) := ∑ x, ν x * f x
def avg {n : ℕ} (f : S → ℝ) (x : Fin n → S) := (∑ i, f (x i))/(n:ℝ)
def miss {n : ℕ} (f : S → ℝ) (μ r : ℝ) (x : Fin n → S) : ℝ :=
  if |avg f x - μ| ≤ r then 0 else 1


theorem calculus (F G : ℝ → ℝ) (μ r : ℝ) (pf : ∀ x, 0 < F x)
    (df : ∀ x, HasDerivAt F (G x) x) (dg : ∀ x, HasDerivAt G (F x) x)
    (h0 : F 0 = 1) (g0 : G 0 = μ) (hr : 0 ≤ r) :
    F r ≤ exp (r*μ+r^2/2) := by
  have d (x : ℝ) := ((dg x).fun_div (df x) (pf x).ne').fun_sub (hasDerivAt_id' x)
  have dec := antitone_of_hasDerivAt_nonpos d (by
    intro x
    change (F x * F x - G x * G x) / F x ^ 2 - 1 ≤ 0
    rw [sub_nonpos,div_le_iff₀ (pow_pos (pf x) 2)]
    nlinarith [sq_nonneg (G x)])
  have de (x : ℝ) : HasDerivAt (fun y => log (F y) - (y*μ+y*y/2))
      (G x/F x - (μ+x)) x := by
    convert ((df x).log (pf x).ne').fun_sub
      (((hasDerivAt_id' x).mul_const μ).fun_add
      (((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).div_const 2)) using 1
    ring
  have mono : AntitoneOn (fun x => log (F x) - (x*μ+x*x/2)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ))
    · exact fun x _ => (de x).continuousAt.continuousWithinAt
    · exact fun x _ => (de x).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(de x).deriv]
    have hx0 : x ∈ Set.Ici (0:ℝ) := interior_subset hx
    have a : G x / F x - x ≤ G 0 / F 0 - 0 := dec (Set.mem_Ici.mp hx0)
    rw [h0,g0,div_one] at a
    linarith only [a]
  have h := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  simp [h0] at h
  exact (log_le_iff_le_exp (pf r)).mp (by linarith only [h])

theorem mgfBound (p f : S → ℝ) (μ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hm : mean p f = μ) (hf : ∀ i, f i ^ 2 = 1)
    (r : ℝ) (hr : 0 ≤ r) :
    ∑ i, p i*exp (r*f i) ≤ exp (r*μ+r^2/2) := by
  let F := fun x : ℝ => ∑ i, p i*exp (x*f i)
  let G := fun x : ℝ => ∑ i, p i*f i*exp (x*f i)
  have pf (x : ℝ) : 0 < F x := by
    have e : ∃ i ∈ univ, 0 < p i := by
      by_contra! a
      have u : ∑ i, p i ≤ 0 := sum_nonpos a
      linarith
    obtain ⟨i,hi,h⟩ := e
    exact sum_pos' (fun j _ => mul_nonneg (hp j) (exp_pos _).le) ⟨i,hi,mul_pos h (exp_pos _)⟩
  have df (x : ℝ) : HasDerivAt F (G x) x := by
    apply HasDerivAt.fun_sum (A:=fun i y => p i*exp (y*f i))
    intro i _
    convert (((hasDerivAt_id' x).mul_const (f i)).exp.const_mul (p i)) using 1
    ring
  have dg (x : ℝ) : HasDerivAt G (F x) x := by
    apply HasDerivAt.fun_sum (A:=fun i y => p i*f i*exp (y*f i))
    intro i _
    convert (((hasDerivAt_id' x).mul_const (f i)).exp.const_mul (p i*f i)) using 1
    linear_combination -p i * exp (x*f i) * hf i
  have h0 : F 0 = 1 := by simp [F,sp]
  have g0 : G 0 = μ := by simpa [G,mean] using hm
  exact calculus F G μ r pf df dg h0 g0 hr

def bet {n : ℕ} (f : S → ℝ) (μ r : ℝ) (x : Fin n → S) :=
  exp (r*(∑ i, f (x i)) - n*(r*(μ+r)))

theorem expLower : 80 ≤ exp (9/2) := by
  have e : (9:ℝ)/2 = (100:ℕ)*(9/200:ℝ) := by norm_num
  rw [e,exp_nat_mul]
  exact le_trans (by norm_num : (80:ℝ) ≤ (9/200+1)^100)
    (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _)

theorem betMean (n : ℕ) (p f : S → ℝ) (μ r : ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hm : mean p f = μ) (hf : ∀ i, f i ^ 2 = 1)
    (hr : 0 < r) :
    mean (iid n p) (bet f μ r) ≤ exp (-(n*r^2/2)) := by
  have a := mgfBound p f μ hp sp hm hf r hr.le
  have g (x : Fin n → S) : iid n p x * bet f μ r x =
      iid n (fun i => p i*exp (r*f i)) x / exp (n*(r*(μ+r))) := by
    unfold bet iid
    rw [exp_sub,← mul_div_assoc,prod_mul_distrib,← exp_sum,← mul_sum]
  unfold mean
  simp only [g,div_eq_mul_inv,← sum_mul,total]
  rw [← div_eq_mul_inv]
  have h := pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (hp i) (exp_pos _).le) a n
  rw [← exp_nat_mul] at h
  refine le_trans (div_le_div_of_nonneg_right h (exp_pos _).le) ?_
  rw [← exp_sub]
  exact exp_le_exp.mpr (by linarith)

theorem tailBound (n : ℕ) (p f : S → ℝ) (μ r α : ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hm : mean p f = μ) (hf : ∀ i, f i ^ 2 = 1)
    (hr : 0 < r) (hα : 0 ≤ α)
    (hn : (n=0 ∧ |μ| ≤ r) ∨ (0 < n ∧ exp (-(n*r^2/2)) ≤ α/2)) :
    mean (iid n p) (miss f μ r) ≤ α := by
  rcases hn with ⟨rfl,hb⟩|⟨h,hb⟩
  · simpa [mean,miss,avg,hb] using hα
  have hN : 0 < (n:ℝ) := by exact_mod_cast h
  have a := betMean n p f μ r hp sp hm hf hr
  have b := betMean n p (fun i => -f i) (-μ) r hp sp
    (by simpa [mean,mul_neg,sum_neg_distrib] using congrArg Neg.neg hm)
    (by simp [hf]) hr
  refine le_trans ?_ (show mean (iid n p) (bet f μ r) +
    mean (iid n p) (bet (fun i => -f i) (-μ) r) ≤ α by linarith)
  unfold mean
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hp _)
  unfold miss bet
  rw [sum_neg_distrib]
  split
  · positivity
  rename_i he
  rw [abs_le,avg] at he
  by_cases k : (∑ i, f (x i))/(n:ℝ) - μ ≤ r
  · have l : (∑ i, f (x i))/(n:ℝ) < μ-r := by
      by_contra! e
      exact he ⟨by linarith,k⟩
    have d := (div_lt_iff₀ hN).mp l
    apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [Real.one_le_exp_iff]
    linarith [mul_lt_mul_of_pos_left d hr]
  · have d := (lt_div_iff₀ hN).mp (show μ+r < (∑ i, f (x i))/(n:ℝ) by linarith)
    apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [Real.one_le_exp_iff]
    linarith [mul_lt_mul_of_pos_left d hr]

theorem control (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n * (1-n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ,mul_assoc]
    apply le_trans _ ih
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (sq_nonneg x)]) (by positivity)

theorem jointOverlap (p g : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (sp : ∑ s, p s = 1) (sg : ∑ s, p s * g s = 1)
    (sq : ∑ s, p s * g s ^ 2 ≤ 5/4) :
    3/4 ≤ ∑ s, min (p s) (p s * g s) := by
  have h (s : S) :
      3/2 * (p s*g s) - p s / 8 - (p s*g s^2)/2 ≤ min (p s) (p s*g s) := by
    exact le_min (by linarith [mul_nonneg (hp s) (sq_nonneg (g s - 3/2))])
      (by linarith [mul_nonneg (hp s) (sq_nonneg (g s - 1/2))])
  refine le_trans ?_ (sum_le_sum fun i _ => h i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sg]
  simp only [div_eq_mul_inv, ← sum_mul, sp]
  linarith

theorem productOverlap (n : ℕ) (p g : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (sp : ∑ s, p s = 1) (sg : ∑ s, p s * g s = 1)
    (sq : (n:ℝ)*((∑ s, p s*g s^2)-1) ≤ 1/16) :
    3/4 ≤ ∑ x, min (iid n p x) (iid n (fun s => p s*g s) x) := by
  have mul (x : Fin n → S) : iid n (fun s => p s*g s) x = iid n p x * iid n g x :=
    prod_mul_distrib
  simp only [mul]
  refine jointOverlap _ _ (fun x => prod_nonneg fun i _ => hp _) (by rw [total,sp,one_pow]) ?_ ?_
  · simp only [← mul]
    rw [total,sg,one_pow]
  have e (x : Fin n → S) : iid n p x * iid n g x ^ 2 =
      iid n (fun s => p s*g s^2) x := by simp only [iid,prod_mul_distrib,prod_pow]
  simp only [e]
  rw [total]
  let a := ∑ s, p s*g s^2
  have ha : 0 ≤ a := sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  change a^n ≤ 5/4
  rcases le_total a 1 with h|h
  · linarith [show a^n ≤ 1 from pow_le_one₀ ha h]
  have z := control (a-1) (sub_nonneg.mpr h) n
  rw [show 1+(a-1)=a by ring] at z
  change (n:ℝ)*(a-1) ≤ 1/16 at sq
  linarith [mul_le_mul_of_nonneg_left sq (pow_nonneg ha n)]

def close (n : ℕ) (p q : S → ℝ) :=
  3/4 ≤ ∑ x, min (iid n p x) (iid n q x)

theorem near (n : ℕ) (p q : S → ℝ) (r : ℝ)
    (hp : ∀ i, 1/16 ≤ p i) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hd : ∀ i, |q i-p i| ≤ r/64)
    (hk : Fintype.card S ≤ 8) (hn : (n:ℝ)*r^2 ≤ 1) : close n p q := by
  let g := fun i => q i/p i
  have e (i : S) : p i*g i = q i := mul_div_cancel₀ _ (by linarith [hp i])
  have b (i : S) : p i*g i^2 ≤ 2*q i-p i+r^2/256 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    rw [sq_abs,← e i] at h
    have u : p i*(g i-1)^2 ≤ r^2/256 := by
      apply le_of_mul_le_mul_left _ (show 0 < p i by linarith [hp i])
      linarith [mul_le_mul_of_nonneg_right (hp i) (sq_nonneg r)]
    linarith [e i]
  have a := sum_le_sum (s:=univ) (fun i _ => b i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sp,sq,sum_const,card_univ,nsmul_eq_mul] at a
  have hk' : (Fintype.card S : ℝ) ≤ 8 := by exact_mod_cast hk
  have c : (∑ i, p i*g i^2)-1 ≤ r^2/32 := by
    linarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg r)]
  have v := productOverlap n p g (fun i => by linarith [hp i]) sp (by simp only [e,sq])
    (by linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  unfold close
  simpa only [e] using v

variable {U : Type} [Fintype U]
def joint (p : S → ℝ) (q : U → ℝ) (o : S × U) := p o.1*q o.2
def loss (p : S → ℝ) (H : S → ℝ) (t w : ℝ) :=
  ∑ i, if t ≤ H i ∧ H i ≤ t+w then (0:ℝ) else p i

theorem separate (n m : ℕ) (p q : S → ℝ) (a b : U → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hr : close n p q) (hu : close m a b) (t s w : ℝ)
    (H : ((Fin n → S) × (Fin m → U)) → ℝ)
    (h0 : loss (joint (iid n p) (iid m a)) H t w ≤ 1/10)
    (h1 : loss (joint (iid n q) (iid m b)) H s w ≤ 1/10) :
    s-t ≤ w := by
  by_contra! bad
  unfold close at hr hu
  have k := mul_le_mul hr hu (by norm_num) (by linarith)
  apply (show ¬ ((3:ℝ)/4*(3/4) ≤ 1/10+1/10) by norm_num)
  refine k.trans (le_trans ?_ (add_le_add h0 h1))
  unfold loss
  rw [← sum_add_distrib,Fintype.sum_prod_type,sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  have u := le_min (show 0 ≤ iid n p x from prod_nonneg fun i _ => hp _)
    (show 0 ≤ iid n q x from prod_nonneg fun i _ => hq _)
  have v := le_min (show 0 ≤ iid m a y from prod_nonneg fun i _ => ha _)
    (show 0 ≤ iid m b y from prod_nonneg fun i _ => hb _)
  have f := mul_le_mul (min_le_left (iid n p x) (iid n q x)) (min_le_left _ _) v (u.trans (min_le_left _ _))
  have g := mul_le_mul (min_le_right (iid n p x) (iid n q x)) (min_le_right _ _) v (u.trans (min_le_right _ _))
  dsimp only [joint]
  split_ifs with i j
  · linarith [i.2,j.1]
  · simpa using g
  · simpa using f
  · linarith [mul_nonneg u v]

abbrev Triple := Bool × Bool × Bool
abbrev Pair := Bool × Bool
def bit (i : Bool) : ℝ := if i then 1 else -1
def routine (t a b z : ℝ) (o : Triple) :=
  (1+bit o.1*bit o.2.1*(t*a)+bit o.1*bit o.2.2*(t*b)+bit o.2.1*bit o.2.2*z)/8
def audit (t : ℝ) (o : Pair) := (1+bit o.1*bit o.2*t)/4
def model (l τ ρ t a b z : ℝ) :=
  0 ≤ t ∧ t ≤ τ ∧ l ≤ a ∧ a ≤ 1/2 ∧ l ≤ b ∧ b ≤ 1/2 ∧ |z-a*b| ≤ ρ ∧
  ∀ i j, 0 ≤ (1+bit i*a+bit j*b+bit i*bit j*z)/4
abbrev Sample (n m : ℕ) := (Fin n → Triple) × (Fin m → Pair)
def honest {n m : ℕ} (l τ ρ w : ℝ) (H : Sample n m → ℝ) :=
  ∀ t a b z, model l τ ρ t a b z →
    loss (joint (iid n (routine t a b z)) (iid m (audit t))) H t w ≤ 1/10
theorem routineTotal (t a b z : ℝ) : ∑ i, routine t a b z i = 1 := by
  simp [routine,bit,Fintype.sum_prod_type]
  ring
theorem auditTotal (t : ℝ) : ∑ i, audit t i = 1 := by
  simp [audit,bit,Fintype.sum_prod_type]
  ring
theorem baseline {t a z : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (ha : 0 ≤ a) (hb : a ≤ 1/4) (hz : 0 ≤ z) (hv : z ≤ 1/16) :
    ∀ o, 1/16 ≤ routine t a a z o := by
  have h : 0 ≤ t*a := by positivity
  have k : t*a ≤ 1/8 := by nlinarith [mul_le_mul hu hb ha (by norm_num)]
  rintro ⟨i,j,u⟩
  cases i <;> cases j <;> cases u <;> simp [routine,bit] <;> linarith

theorem auditBase {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    ∀ o, 1/16 ≤ audit t o := by
  rintro ⟨i,j⟩
  cases i <;> cases j <;> simp [audit,bit] <;> linarith

theorem submodel {l τ ρ t a z : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (hu : t ≤ τ)
    (ha : l ≤ a) (hb : a ≤ 1/4) (hz : 0 ≤ z) (hv : z ≤ 1/16)
    (hc : |z-a^2| ≤ ρ) : model l τ ρ t a a z := by
  refine ⟨ht,hu,ha,by linarith,ha,by linarith,by simpa [sq] using hc,?_⟩
  intro i j
  cases i <;> cases j <;> simp [bit] <;> linarith

theorem comparison {n m : ℕ} {H : Sample n m → ℝ} {l τ ρ w r v t s a b z y : ℝ}
    (hl : 0 < l) (hu : τ ≤ 1/2) (hw : honest l τ ρ w H)
    (hn : (n:ℝ)*r^2 ≤ 1) (hm : (m:ℝ)*v^2 ≤ 1)
    (ht : 0 ≤ t) (hs : t ≤ s) (hc : s ≤ τ) (hd : s-t ≤ v/16)
    (ha : l ≤ a) (ha' : a ≤ 1/4) (hb : l ≤ b) (hb' : b ≤ 1/4)
    (hy : 0 ≤ y) (hzy : y ≤ z) (hz : z ≤ 1/16)
    (hp : |z-a^2| ≤ ρ) (hq : |y-b^2| ≤ ρ)
    (hxy : 0 ≤ s*b-t*a) (hr : 2*(s*b-t*a)+(z-y) ≤ r/8) :
    s-t ≤ w := by
  have A := baseline ht (hs.trans (hc.trans hu)) (hl.le.trans ha) ha' (hy.trans hzy) hz
  have B := baseline (ht.trans hs) (hc.trans hu) (hl.le.trans hb) hb' hy (hzy.trans hz)
  have C := auditBase ht (hs.trans (hc.trans hu))
  have D := auditBase (ht.trans hs) (hc.trans hu)
  refine separate n m _ _ _ _ (fun i => (by norm_num : (0:ℝ) ≤ 1/16).trans (A i))
    (fun i => (by norm_num : (0:ℝ) ≤ 1/16).trans (B i))
    (fun i => (by norm_num : (0:ℝ) ≤ 1/16).trans (C i))
    (fun i => (by norm_num : (0:ℝ) ≤ 1/16).trans (D i)) ?_ ?_ t s w H
    (hw _ _ _ _ (submodel hl ht (hs.trans hc) ha ha' (hy.trans hzy) hz hp))
    (hw _ _ _ _ (submodel hl (ht.trans hs) hc hb hb' hy (hzy.trans hz) hq))
  · apply near n _ _ r A (routineTotal _ _ _ _) (routineTotal _ _ _ _) _ (by decide) hn
    rintro ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> simp [routine,bit,abs_le] <;> constructor <;> linarith
  · apply near m _ _ v C (auditTotal _) (auditTotal _) _ (by decide) hm
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [audit,bit,abs_le] <;> constructor <;> linarith

theorem firstPair {n m : ℕ} {H : Sample n m → ℝ} {l τ ρ w r v : ℝ}
    (hl : 0 < l) (hl' : l ≤ 1/8) (ht : 0 < τ) (hu : τ ≤ 1/2) (hc : 0 ≤ ρ)
    (hw : honest l τ ρ w H) (hr : 0 < r) (hv : 0 < v)
    (hn : (n:ℝ)*r^2 ≤ 1) (hm : (m:ℝ)*v^2 ≤ 1) :
    min (min τ v) (r/l) / 128 ≤ w := by
  let h := min (min τ v) (r/l) / 128
  have hp : 0 < h := by unfold h; positivity
  have e : 128*h ≤ min (min τ v) (r/l) := by unfold h; linarith
  obtain ⟨⟨h1,h2⟩,h3⟩ := (show (128*h ≤ τ ∧ 128*h ≤ v) ∧ 128*h ≤ r/l by
    simpa only [le_min_iff] using e)
  have hz : l^2 ≤ 1/16 := by nlinarith
  have ha : l ≤ 1/4 := by linarith
  have he : |l^2-l^2| ≤ ρ := by simpa using hc
  have k := comparison hl hu hw hn hm (le_refl (0:ℝ)) hp.le (by linarith) (by linarith)
    le_rfl ha le_rfl ha (sq_nonneg l) le_rfl hz he he (by nlinarith)
    (by linarith [(le_div_iff₀ hl).mp h3])
  simpa using k

theorem secondPair {n m : ℕ} {H : Sample n m → ℝ} {l τ ρ w r v : ℝ}
    (hl : 0 < l) (hl' : l ≤ 1/8) (ht : 0 < τ) (hu : τ ≤ 1/2) (hc : 0 ≤ ρ)
    (hw : honest l τ ρ w H) (hr : 0 < r) (hv : 0 < v)
    (hn : (n:ℝ)*r^2 ≤ 1) (hm : (m:ℝ)*v^2 ≤ 1) :
    min (min τ v) (τ*(ρ+r)/l^2) / 128 ≤ w := by
  let h := min (min τ v) (τ*(ρ+r)/l^2) / 128
  let t := τ/2
  let b := 2*l*t/(t+h)
  have hp : 0 < h := by unfold h; positivity
  have et : t = τ/2 := rfl
  have pt : 0 < t := by linarith
  have e : 128*h ≤ min (min τ v) (τ*(ρ+r)/l^2) := by unfold h; linarith
  obtain ⟨⟨h1,h2⟩,h3⟩ := (show (128*h ≤ τ ∧ 128*h ≤ v) ∧ 128*h ≤ τ*(ρ+r)/l^2 by
    simpa only [le_min_iff] using e)
  have ht' : h ≤ t := by linarith
  have f : (t+h)*b = t*(2*l) := by
    unfold b
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  have lo : l ≤ b := (le_div_iff₀ (by positivity : 0 < t+h)).mpr (by nlinarith)
  have hi : b < 2*l := (div_lt_iff₀ (by positivity : 0 < t+h)).mpr (by nlinarith)
  let z := (2*l)^2
  have hz : z ≤ 1/16 := by unfold z; nlinarith
  have hzb : b^2 ≤ z := pow_le_pow_left₀ (hl.le.trans lo) hi.le 2
  have d : z-b^2 ≤ (ρ+r)/8 := by
    apply le_of_mul_le_mul_left _ pt
    have k : t*(2*l-b) = h*b := by linarith
    calc
      t*(z-b^2) = t*(2*l-b)*(2*l+b) := by unfold z; ring
      _ = h*b*(2*l+b) := by rw [k]
      _ ≤ h*(2*l)*(4*l) := mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
      _ ≤ t*((ρ+r)/8) := by
        rw [et]
        linarith [(le_div_iff₀ (pow_pos hl 2)).mp h3]
  let y := min z (b^2+ρ)
  have hy : b^2 ≤ y := le_min hzb (by linarith)
  have hyz : y ≤ z := min_le_left _ _
  have hcy : |y-b^2| ≤ ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    linarith [show y ≤ b^2+ρ from min_le_right _ _]
  have hd : z-y ≤ r/8 := by
    unfold y
    rcases le_total z (b^2+ρ) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have k := comparison hl hu hw hn hm pt.le (show t ≤ t+h by linarith) (by linarith)
    (by linarith) (show l ≤ 2*l by linarith) (by linarith) lo (by linarith)
    ((sq_nonneg b).trans hy) hyz hz (by simpa [z] using hc) hcy (by linarith) (by linarith)
  change h ≤ w
  linarith

/-- At zero audit size the audit cap is omitted by setting v = τ. -/
def radius (m : ℕ) (τ : ℝ) := if m = 0 then τ else 1/Real.sqrt (m:ℝ)
def rate (n m : ℕ) (l τ ρ : ℝ) :=
  min (min τ (radius m τ)) (1/(l*Real.sqrt (n:ℝ))+τ/l^2*(ρ+1/Real.sqrt (n:ℝ)))
def minimax (n m : ℕ) (l τ ρ : ℝ) :=
  sInf {w : ℝ | ∃ H : Sample n m → ℝ, honest l τ ρ w H}

theorem resolution (n : ℕ) (τ : ℝ) (ht : 0 < τ) :
    0 < radius n τ ∧ (n:ℝ)*(radius n τ)^2 ≤ 1 := by
  unfold radius
  split
  · rename_i e
    subst n
    simpa using ht
  rename_i h
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  refine ⟨by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt hn.le,one_pow,mul_div_cancel₀ _ hn.ne']

/-- The lower half of Theorem 3 for the full routine triples and audit
pairs, with an arbitrary statistic of both samples and 90% coverage. -/
theorem minimaxLower (n m : ℕ) (l τ ρ : ℝ) (hn : 0 < n) (hl : 0 < l)
    (hl' : l ≤ 1/8) (ht : 0 < τ) (hu : τ ≤ 1/2) (hc : 0 ≤ ρ) :
    rate n m l τ ρ / 256 ≤ minimax n m l τ ρ := by
  apply le_csInf
  · refine ⟨τ,fun _ => τ,?_⟩
    intro t a b z h
    have e := h.2.1
    have f : τ ≤ t+τ := by linarith [h.1]
    norm_num [loss,e,f]
  rintro w ⟨H,hw⟩
  obtain ⟨pr,hr⟩ := resolution n τ ht
  obtain ⟨pv,hv⟩ := resolution m τ ht
  have h1 := firstPair hl hl' ht hu hc hw pr pv hr hv
  have h2 := secondPair hl hl' ht hu hc hw pr pv hr hv
  let L := min τ (radius m τ)
  let x := radius n τ / l
  let y := τ*(ρ+radius n τ)/l^2
  have h3 : min L (x+y) ≤ min L x + min L y := by
    have pa : 0 ≤ min L x := by unfold L x; positivity
    have pb : 0 ≤ min L y := by unfold L y; positivity
    rcases le_total L x with u|u
    · rw [min_eq_left u]
      linarith [min_le_left L (x+y)]
    rw [min_eq_right u]
    rcases le_total L y with v|v
    · rw [min_eq_left v]
      linarith [min_le_left L (x+y),show 0 ≤ x by unfold x; positivity]
    rw [min_eq_right v]
    exact min_le_right _ _
  have e : rate n m l τ ρ = min L (x+y) := by
    unfold rate L x y
    rw [show radius n τ = 1/Real.sqrt (n:ℝ) by simp [radius,hn.ne']]
    congr 1
    ring
  rw [e]
  change min L x / 128 ≤ w at h1
  change min L y / 128 ≤ w at h2
  linarith
theorem diameter {l a b A B t s δ η : ℝ}
    (hl : 0 < l) (hA : l ≤ A) (hB : l ≤ B)
    (ht : 0 ≤ t) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (hx : s*A ≤ t*a+δ) (hy : s*B ≤ t*b+δ) (hz : a*b ≤ A*B+η) :
    s ≤ t + δ/l + t*η/l^2 := by
  have pa := hl.trans_le hA
  have pb := hl.trans_le hB
  have pr : 0 ≤ η/l^2 := by positivity
  have aux (c C : ℝ) (hc : l ≤ C) (h : s*C ≤ t*c+δ) (hu : c ≤ C*(1+η/l^2)) :
      s ≤ t + δ/l + t*η/l^2 := by
    apply le_of_mul_le_mul_right _ (hl.trans_le hc)
    have hh := mul_le_mul_of_nonneg_left hc (div_nonneg hd hl.le)
    rw [div_mul_cancel₀ _ hl.ne'] at hh
    linarith [mul_le_mul_of_nonneg_left hu ht,show t*η/l^2=t*(η/l^2) by ring,
      show t*η/l^2*C=t*(C*(η/l^2)) by ring]
  by_cases h : a ≤ A*(1+η/l^2)
  · exact aux a A hA hx h
  apply aux b B hB hy
  by_contra! hb
  have p := mul_lt_mul_of_pos_right (lt_of_not_ge h) (show 0 < b by
    exact lt_trans (by positivity) hb)
  have q := mul_le_mul_of_nonneg_left (show B ≤ b by nlinarith) (show 0 ≤ A*(1+η/l^2) by positivity)
  have k := mul_le_mul_of_nonneg_right (show l^2 ≤ A*B by nlinarith [mul_le_mul hA hB hl.le pa.le]) pr
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hl.ne')] at k
  linarith

def upper (l τ ρ r q x y z w : ℝ) :=
  let X := max 0 (x+r)
  let Y := max 0 (y+r)
  let L := max (l^2) (z-r-ρ)
  min (min τ (max 0 (w+q))) (min (min (X/l) (Y/l)) (Real.sqrt (X*Y/L)))
def width (l τ ρ r q t : ℝ) := min (min τ (2*q)) (2*r/l+t*(2*(r+ρ))/l^2)

theorem closedForm {l τ ρ r q x y z w t a b c : ℝ}
    (hl : 0 < l) (ha : l ≤ a) (hb : l ≤ b) (ht : 0 ≤ t) (hu : t ≤ τ)
    (hc : |c-a*b| ≤ ρ) (hx : |x-t*a| ≤ r) (hy : |y-t*b| ≤ r)
    (hz : |z-c| ≤ r) (hw : |w-t| ≤ q) :
    t ≤ upper l τ ρ r q x y z w ∧ upper l τ ρ r q x y z w ≤ t+width l τ ρ r q t := by
  have hr := (abs_nonneg _).trans hx
  have hρ := (abs_nonneg _).trans hc
  rw [abs_le] at hx hy hz hw hc
  let X := max 0 (x+r)
  let Y := max 0 (y+r)
  let L := max (l^2) (z-r-ρ)
  let s := upper l τ ρ r q x y z w
  have hx' : t*a ≤ X := le_max_of_le_right (by linarith)
  have hy' : t*b ≤ Y := le_max_of_le_right (by linarith)
  have px := mul_nonneg ht (hl.le.trans ha)
  have py := mul_nonneg ht (hl.le.trans hb)
  have hL : 0 < L := lt_of_lt_of_le (pow_pos hl 2) (le_max_left _ _)
  have hL' : L ≤ a*b := max_le (by nlinarith [mul_le_mul ha hb hl.le (hl.le.trans ha)]) (by linarith)
  have hts : t ≤ s := by
    refine le_min (le_min hu (le_max_of_le_right (by linarith))) (le_min (le_min ?_ ?_) ?_)
    · exact (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left ha ht).trans hx')
    · exact (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left hb ht).trans hy')
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hL).mpr
    calc
      t^2*L ≤ t^2*(a*b) := mul_le_mul_of_nonneg_left hL' (sq_nonneg _)
      _ = t*a*(t*b) := by ring
      _ ≤ X*Y := mul_le_mul hx' hy' py (px.trans hx')
  refine ⟨hts,?_⟩
  have hs : s ≤ min τ (max 0 (w+q)) := min_le_left _ _
  have hv : s ≤ min (min (X/l) (Y/l)) (Real.sqrt (X*Y/L)) := min_le_right _ _
  change s ≤ t + _
  unfold width
  rw [← sub_le_iff_le_add' ]
  apply le_min
  · have h := le_min_iff.mp hs
    have hw' : s ≤ w+q := h.2.trans (max_le (by linarith) le_rfl)
    exact le_min (by linarith) (by linarith)
  have hpos : 0 ≤ 2*r/l+t*(2*(r+ρ))/l^2 := by positivity
  rcases eq_or_lt_of_le (ht.trans hts) with e|sp
  · linarith
  have h1 := le_min_iff.mp hv
  have h2 := le_min_iff.mp h1.1
  rw [sub_le_iff_le_add',← add_assoc]
  apply diameter (A:=X/s) (B:=Y/s) (a:=a) (b:=b) hl _ _ ht (by positivity) (by positivity)
  · rw [mul_div_cancel₀ _ sp.ne']
    exact max_le (by linarith) (by linarith)
  · rw [mul_div_cancel₀ _ sp.ne']
    exact max_le (by linarith) (by linarith)
  · have h3 := pow_le_pow_left₀ sp.le h1.2 2
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (px.trans hx') (py.trans hy')) hL.le)] at h3
    have h4 := (le_div_iff₀ hL).mp h3
    have h5 : L ≤ X/s*(Y/s) := by
      rw [div_mul_div_comm]
      exact (le_div_iff₀ (by positivity : 0 < s*s)).mpr (by linarith)
    linarith [show z-r-ρ ≤ L from le_max_right _ _]
  · rw [le_div_iff₀ sp,mul_comm]
    exact (le_div_iff₀ hl).mp h2.1
  · rw [le_div_iff₀ sp,mul_comm]
    exact (le_div_iff₀ hl).mp h2.2

theorem combine (p : S → ℝ) (q : U → ℝ) (f : S → ℝ) (g : U → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    mean (joint p q) (fun x => f x.1+g x.2) = mean p f + mean q g := by
  unfold mean joint
  rw [Fintype.sum_prod_type]
  have e (i : S) (j : U) : p i * q j * (f i + g j) =
      (p i*f i)*q j + p i*(q j*g j) := by ring
  simp only [e,sum_add_distrib,← mul_sum,hq,mul_one,← sum_mul,hp,one_mul]

def fail (t H R : ℝ) : ℝ := if t ≤ H ∧ H ≤ t+R then 0 else 1
def risk {n m : ℕ} (p : S → ℝ) (q : U → ℝ) (X Y Z : S → ℝ) (W : U → ℝ)
    (l τ ρ r u t : ℝ) :=
  mean (joint (iid n p) (iid m q)) (fun s =>
    fail t (upper l τ ρ r u (avg X s.1) (avg Y s.1) (avg Z s.1) (avg W s.2))
      (width l τ ρ r u t))

/-- Finite-sample simultaneous bound for three routine moments and
one independent audit moment. No audits are needed when u ≥ τ. -/
theorem coverage (n m : ℕ) (p : S → ℝ) (q : U → ℝ) (X Y Z : S → ℝ) (W : U → ℝ)
    (l τ ρ r u t a b c α : ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    (hx : mean p X = t*a) (hy : mean p Y = t*b)
    (hz : mean p Z = c) (hw : mean q W = t)
    (sx : ∀ i, X i ^ 2 = 1) (sy : ∀ i, Y i ^ 2 = 1)
    (sz : ∀ i, Z i ^ 2 = 1) (sw : ∀ i, W i ^ 2 = 1)
    (hl : 0 < l) (ha : l ≤ a) (hb : l ≤ b) (ht : 0 ≤ t) (hu : t ≤ τ)
    (hc : |c-a*b| ≤ ρ) (hr : 0 < r) (hu' : 0 < u) (hα : 0 < α)
    (hn : (0 < n ∧ exp (-(n*r^2/2)) ≤ α/8)) (hm : (m=0 ∧ τ ≤ u) ∨ (0 < m ∧ exp (-(m*u^2/2)) ≤ α/8)) :
    risk (n:=n) (m:=m) p q X Y Z W l τ ρ r u t ≤ α := by

  have kn : 0 < n ∧ exp (-(n*r^2/2)) ≤ α/4/2 := ⟨hn.1,by linarith [hn.2]⟩
  have km : (m=0 ∧ |t| ≤ u) ∨ (0 < m ∧ exp (-(m*u^2/2)) ≤ α/4/2) := by
    rw [abs_of_nonneg ht]
    exact hm.imp (fun h => ⟨h.1,hu.trans h.2⟩) (fun h => ⟨h.1,by linarith [h.2]⟩)
  let F := fun x : Fin n → S => miss X (t*a) r x + miss Y (t*b) r x + miss Z c r x
  let G := fun y : Fin m → U => miss W t u y
  have few : mean (iid n p) F + mean (iid m q) G ≤ α := by
    have m1 := tailBound n p X _ r (α/4) hp sp hx sx hr (by positivity) (Or.inr kn)
    have m2 := tailBound n p Y _ r (α/4) hp sp hy sy hr (by positivity) (Or.inr kn)
    have m3 := tailBound n p Z _ r (α/4) hp sp hz sz hr (by positivity) (Or.inr kn)
    have m4 := tailBound m q W _ u (α/4) hq sq hw sw hu' (by positivity) km
    simp only [mean,F,G,mul_add,sum_add_distrib] at *
    linarith
  rw [← combine _ _ F G (by rw [total,sp,one_pow]) (by rw [total,sq,one_pow])] at few
  refine le_trans ?_ few
  unfold risk mean
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (prod_nonneg fun i _ => hp (x i)) (prod_nonneg fun i _ => hq (y i)))
  dsimp only [fail,F,G,miss]
  split_ifs with h <;> norm_num
  exact (h (closedForm hl ha hb ht hu hc (by assumption) (by assumption) (by assumption) (by assumption))).elim

def X (o : Triple) := bit o.1*bit o.2.1
def Y (o : Triple) := bit o.1*bit o.2.2
def Z (o : Triple) := bit o.2.1*bit o.2.2
def W (o : Pair) := bit o.1*bit o.2

theorem routinePos {l τ ρ t a b z : ℝ} (h : model l τ ρ t a b z) (hu : τ ≤ 1/2) :
    ∀ i, 0 ≤ routine t a b z i := by
  obtain ⟨ht,hτ,_,_,_,_,_,hc⟩ := h
  intro o
  have e : routine t a b z o =
      (1+t)/4*((1+X o*a+Y o*b+Z o*z)/4) +
      (1-t)/4*((1-X o*a-Y o*b+Z o*z)/4) := by
    unfold routine X Y Z
    ring
  rw [e]
  apply add_nonneg
  · apply mul_nonneg (by positivity)
    obtain ⟨i,j,k⟩ := o
    cases i <;> cases j <;> cases k <;>
      simp [X,Y,Z,bit] <;> first
      | simpa [bit] using hc true true
      | simpa [bit] using hc true false
      | simpa [bit] using hc false true
      | simpa [bit] using hc false false
  · apply mul_nonneg (by linarith)
    obtain ⟨i,j,k⟩ := o
    cases i <;> cases j <;> cases k <;>
      simp [X,Y,Z,bit,sub_eq_add_neg] <;> first
      | simpa [bit] using hc true true
      | simpa [bit] using hc true false
      | simpa [bit] using hc false true
      | simpa [bit] using hc false false

def estimator {n m : ℕ} (l τ ρ r u : ℝ) (s : Sample n m) :=
  upper l τ ρ r u (avg X s.1) (avg Y s.1) (avg Z s.1) (avg W s.2)

theorem achieves {n m : ℕ} {l τ ρ r u w : ℝ} (hl : 0 < l) (hu : τ ≤ 1/2)
    (hr : 0 < r) (hv : 0 < u)
    (hn : (0 < n ∧ exp (-(n*r^2/2)) ≤ 1/10/8)) (hm : (m=0 ∧ τ ≤ u) ∨ (0 < m ∧ exp (-(m*u^2/2)) ≤ 1/10/8))
    (hw : ∀ t, 0 ≤ t → t ≤ τ → width l τ ρ r u t ≤ w) :
    honest (n:=n) (m:=m) l τ ρ w (estimator l τ ρ r u) := by
  intro t a b z h
  have hp := routinePos h hu
  obtain ⟨ht,ht',ha,_,hb,_,hc,_⟩ := h
  have hq (i : Pair) : 0 ≤ audit t i := by linarith [auditBase ht (ht'.trans hu) i]
  have k : risk (n:=n) (m:=m) (routine t a b z) (audit t) X Y Z W l τ ρ r u t ≤ 1/10 := by
    refine coverage n m _ _ _ _ _ _ _ _ _ _ _ _ a b z _ hp (routineTotal _ _ _ _) hq (auditTotal _)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl ha hb ht ht' hc hr hv (by norm_num) hn hm
    · simp [mean,routine,X,bit,Fintype.sum_prod_type]
      ring
    · simp [mean,routine,Y,bit,Fintype.sum_prod_type]
      ring
    · simp [mean,routine,Z,bit,Fintype.sum_prod_type]
      ring
    · simp [mean,audit,W,bit,Fintype.sum_prod_type]
      ring
    all_goals intro o; simp [X,Y,Z,W,bit]
  refine le_trans ?_ k
  unfold loss risk mean
  apply sum_le_sum
  intro s _
  have hj : 0 ≤ joint (iid n (routine t a b z)) (iid m (audit t)) s :=
    mul_nonneg (prod_nonneg fun i _ => hp _) (prod_nonneg fun i _ => hq _)
  have aux (x d : ℝ) (hd : 0 ≤ d) :
      (if t ≤ x ∧ x ≤ t+w then 0 else d) ≤ d * fail t x (width l τ ρ r u t) := by
    unfold fail
    split
    · apply mul_nonneg hd
      split <;> norm_num
    rename_i h1
    split
    · rename_i h2
      exfalso
      apply h1
      exact ⟨h2.1,by linarith [h2.2,hw t ht ht']⟩
    simp
  exact aux (estimator l τ ρ r u s) _ hj

def pad (k : ℕ) (τ : ℝ) := 3 * radius k τ
theorem padSize (k : ℕ) (τ : ℝ) (hk : 0 < k) :
    0 < k ∧ exp (-(k*(pad k τ)^2/2)) ≤ 1/10/8 := by
  refine ⟨hk,?_⟩
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  have h : (k:ℝ)*(radius k τ)^2 = 1 := by
    simp only [radius,ite_eq_right hk.ne',div_pow,one_pow,Real.sq_sqrt p.le]
    exact mul_div_cancel₀ _ p.ne'
  rw [show -((k:ℝ)*(pad k τ)^2/2) = -(9/2) by unfold pad; linarith, exp_neg, ← one_div]
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 80) expLower).trans (by norm_num)
theorem uniformWidth (n m : ℕ) (l τ ρ t : ℝ) (hn : 0 < n) (_hl : 0 < l)
    (ht : 0 ≤ t) (hu : t ≤ τ) (hc : 0 ≤ ρ) (hp : 0 < τ) :
    width l τ ρ (pad n τ) (pad m τ) t ≤ 6*rate n m l τ ρ := by
  have pr := (resolution n τ hp).1
  have pn : 1/(l*Real.sqrt (n:ℝ)) = radius n τ/l := by
    simp only [radius,ite_eq_right hn.ne']
    ring
  unfold rate width pad
  rw [pn,← show radius n τ = 1/Real.sqrt (n:ℝ) by simp [radius,hn.ne']]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6),mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6)]
  apply min_le_min (min_le_min (by linarith) (by linarith))
  have b : t*(2*(3*radius n τ+ρ)) ≤ 6*τ*(ρ+radius n τ) := by
    nlinarith [mul_nonneg ht hc,mul_le_mul_of_nonneg_right hu (add_nonneg hc pr.le)]
  have h := div_le_div_of_nonneg_right b (sq_nonneg l)
  convert add_le_add (le_refl (6*radius n τ/l)) h using 1 <;> ring

/-- Theorem 3. Matching constants for 90% coverage at arbitrary
routine and audit sample sizes n > 0 and m ≥ 0. -/
theorem twoSided (n m : ℕ) (l τ ρ : ℝ) (hn : 0 < n) (hl : 0 < l)
    (hl' : l ≤ 1/8) (ht : 0 < τ) (hu : τ ≤ 1/2) (hc : 0 ≤ ρ) :
    rate n m l τ ρ / 256 ≤ minimax n m l τ ρ ∧
    minimax n m l τ ρ ≤ 6*rate n m l τ ρ := by
  refine ⟨minimaxLower n m l τ ρ hn hl hl' ht hu hc,?_⟩
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro w ⟨H,hw⟩
    obtain ⟨pr,hr⟩ := resolution n τ ht
    obtain ⟨pv,hv⟩ := resolution m τ ht
    exact le_trans (by positivity) (firstPair hl hl' ht hu hc hw pr pv hr hv)
  have p (k : ℕ) : 0 < pad k τ := mul_pos (by norm_num) (resolution k τ ht).1
  refine ⟨_,achieves hl hu (p n) (p m) (padSize n τ hn) ?_
    (fun t a b => uniformWidth n m l τ ρ t hn hl a b hc ht)⟩
  rcases Nat.eq_zero_or_pos m with e|e
  · subst m
    left
    simp [pad,radius]
    linarith
  exact Or.inr (padSize m τ e)

def cutoff (k : ℕ) (α : ℝ) :=
  if k = 0 then 1 else sqrt (2*log (8/α)/(k:ℝ))

theorem cutoffSpec (α : ℝ) (ha : 0 < α) (hb : α < 1) (k : ℕ) (hk : 0 < k) :
    0 < cutoff k α ∧ exp (-(k*(cutoff k α)^2/2)) ≤ α/8 := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have h : 1 < 8/α := (lt_div_iff₀ ha).mpr (by linarith)
  have hlog := log_pos h
  simp only [cutoff,ite_eq_right hk.ne']
  refine ⟨by positivity,?_⟩
  rw [sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne',
    show 2*log (8/α)/2 = log (8/α) by ring,exp_neg,exp_log (by linarith : 0 < 8/α)]
  simp

/-- The paper's closed-form alternative in Theorem 2. A zero audit
count yields an inactive audit cap since the alignment is at most 1/2. -/
theorem logCoverage (n m : ℕ) (p : S → ℝ) (q : U → ℝ) (X Y Z : S → ℝ) (W : U → ℝ)
    (l τ ρ t a b c α : ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    (hx : mean p X = t*a) (hy : mean p Y = t*b)
    (hz : mean p Z = c) (hw : mean q W = t)
    (sx : ∀ i, X i ^ 2 = 1) (sy : ∀ i, Y i ^ 2 = 1)
    (sz : ∀ i, Z i ^ 2 = 1) (sw : ∀ i, W i ^ 2 = 1)
    (hl : 0 < l) (ha : l ≤ a) (hb : l ≤ b) (ht : 0 ≤ t) (hu : t ≤ τ)
    (hc : |c-a*b| ≤ ρ) (hτ : τ ≤ 1/2) (hα : 0 < α) (hα' : α < 1) (hn : 0 < n) :
    risk (n:=n) (m:=m) p q X Y Z W l τ ρ (cutoff n α) (cutoff m α) t ≤ α := by
  obtain ⟨hr,er⟩ := cutoffSpec α hα hα' n hn
  refine coverage n m p q X Y Z W l τ ρ _ _ t a b c α hp sp hq sq hx hy hz hw
    sx sy sz sw hl ha hb ht hu hc hr ?_ hα ⟨hn,er⟩ ?_
  · rcases Nat.eq_zero_or_pos m with e|e
    · simp [e,cutoff]
    exact (cutoffSpec α hα hα' m e).1
  rcases Nat.eq_zero_or_pos m with e|e
  · left
    exact ⟨e,by simp [e,cutoff]; linarith⟩
  exact Or.inr ⟨e,(cutoffSpec α hα hα' m e).2⟩
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real
abbrev Candidate := ℝ × ℝ × ℝ × ℝ

def feasible (l τ ρ r u x y z w : ℝ) : Set Candidate :=
  {v | model l τ ρ v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
    |x-v.1*v.2.1| ≤ r ∧ |y-v.1*v.2.2.1| ≤ r ∧
    |z-v.2.2.2| ≤ r ∧ |w-v.1| ≤ u}

theorem compactCandidates (l τ ρ r u x y z w : ℝ) :
    IsCompact (feasible l τ ρ r u x y z w) := by
  have hc : IsClosed (feasible l τ ρ r u x y z w) := by
    simp only [feasible,model,Set.ofPred_and,Set.ofPred_forall]
    repeat' apply IsClosed.inter
    all_goals try (apply isClosed_iInter; intro i; apply isClosed_iInter; intro j)
    all_goals apply isClosed_le <;> fun_prop
  apply (isCompact_Icc (a:=((0,l,l,z-r) : Candidate)) (b:=(τ,1/2,1/2,z+r))).of_isClosed_subset hc
  rintro ⟨s,a,b,c⟩ ⟨⟨hs,hs',ha,ha',hb,hb',_,_⟩,_,_,hz,_⟩
  change |z-c| ≤ r at hz
  rw [abs_le] at hz
  exact ⟨⟨hs,ha,hb,show z-r ≤ c by linarith⟩,⟨hs',ha',hb',show c ≤ z+r by linarith⟩⟩

open Classical in
def optimal (l τ ρ r u x y z w : ℝ) : ℝ :=
  let C := feasible l τ ρ r u x y z w
  if C.Nonempty then sSup (Prod.fst '' C) else τ

theorem attained {l τ ρ r u x y z w : ℝ}
    (h : (feasible l τ ρ r u x y z w).Nonempty) :
    IsGreatest (Prod.fst '' feasible l τ ρ r u x y z w) (optimal l τ ρ r u x y z w) := by
  have k := (compactCandidates l τ ρ r u x y z w).image continuous_fst
  simp only [optimal,ite_eq_left h]
  exact ⟨k.sSup_mem (h.image _),fun _ he => le_csSup k.bddAbove he⟩

theorem emptyFallback {l τ ρ r u x y z w : ℝ}
    (h : ¬ (feasible l τ ρ r u x y z w).Nonempty) :
    optimal l τ ρ r u x y z w = τ := by simp [optimal,h]

theorem dominated {l τ ρ r u x y z w : ℝ} (hl : 0 < l)
    (h : (feasible l τ ρ r u x y z w).Nonempty) :
    optimal l τ ρ r u x y z w ≤ upper l τ ρ r u x y z w := by
  obtain ⟨⟨s,a,b,c⟩,⟨⟨ht,hu,ha,_,hb,_,hc,_⟩,hx,hy,hz,hw⟩,e⟩ := (attained h).1
  rw [← e]
  exact (closedForm hl ha hb ht hu hc hx hy hz hw).1

theorem sandwich {l τ ρ r q x y z w t a b c : ℝ}
    (hl : 0 < l) (hm : model l τ ρ t a b c)
    (hx : |x-t*a| ≤ r) (hy : |y-t*b| ≤ r)
    (hz : |z-c| ≤ r) (hw : |w-t| ≤ q) :
    t ≤ optimal l τ ρ r q x y z w ∧ optimal l τ ρ r q x y z w ≤ t+width l τ ρ r q t := by
  have h : (t,a,b,c) ∈ feasible l τ ρ r q x y z w := ⟨hm,hx,hy,hz,hw⟩
  have he : (feasible l τ ρ r q x y z w).Nonempty := ⟨_,h⟩
  obtain ⟨ht,hu,ha,_,hb,_,hc,_⟩ := hm
  exact ⟨(attained he).2 ⟨_,h,rfl⟩,(dominated hl he).trans (closedForm hl ha hb ht hu hc hx hy hz hw).2⟩

def tightened (l τ ρ r u x y z w : ℝ) :=
  min (upper l τ ρ r u x y z w)
    (min (max 0 (x+r)) (max 0 (y+r)) / (2*max (l^2) (z-r-ρ)))

theorem refined {l τ ρ r u x y z w : ℝ} (hl : 0 < l)
    (h : (feasible l τ ρ r u x y z w).Nonempty) :
    optimal l τ ρ r u x y z w ≤ tightened l τ ρ r u x y z w ∧
    tightened l τ ρ r u x y z w ≤ upper l τ ρ r u x y z w := by
  refine ⟨le_min (dominated hl h) ?_,min_le_left _ _⟩
  obtain ⟨v,hv,e⟩ := (attained h).1
  obtain ⟨s,a,b,c⟩ := v
  change model l τ ρ s a b c ∧ |x-s*a| ≤ r ∧ |y-s*b| ≤ r ∧ |z-c| ≤ r ∧ _ at hv
  obtain ⟨⟨hs,_,ha,hA,hb,hB,hc,_⟩,hx,hy,hz,_⟩ := hv
  rw [abs_le] at hc hx hy hz
  have p : 0 < max (l^2) (z-r-ρ) := lt_of_lt_of_le (pow_pos hl 2) (le_max_left _ _)
  have k : max (l^2) (z-r-ρ) ≤ a*b :=
    max_le (by nlinarith [mul_le_mul ha hb hl.le (hl.le.trans ha)]) (by linarith)
  rw [← e,le_div_iff₀ (by positivity)]
  apply le_min
  · apply le_max_of_le_right
    have h1 : 2*max (l^2) (z-r-ρ) ≤ a := by nlinarith [mul_le_mul_of_nonneg_left hB (hl.le.trans ha)]
    exact (mul_le_mul_of_nonneg_left h1 hs).trans (by linarith)
  · apply le_max_of_le_right
    have h1 : 2*max (l^2) (z-r-ρ) ≤ b := by nlinarith [mul_le_mul_of_nonneg_left hA (hl.le.trans hb)]
    exact (mul_le_mul_of_nonneg_left h1 hs).trans (by linarith)

theorem strictGain :
    let l : ℝ := 1/10
    let τ : ℝ := 1/2
    let r : ℝ := 1/100
    let x : ℝ := 21/100
    let y : ℝ := 7/100
    let z : ℝ := 11/100
    optimal l τ 0 r 1 x y z 0 = 2/5 ∧
    tightened l τ 0 r 1 x y z 0 = 2/5 ∧ 2/5 < upper l τ 0 r 1 x y z 0 := by
  intro l τ r x y z
  have hv : ((2/5,1/2,1/5,1/10) : Candidate) ∈ feasible l τ 0 r 1 x y z 0 := by
    norm_num [feasible,model,l,τ,r,x,y,z,abs_le,bit]
  have h : (feasible l τ 0 r 1 x y z 0).Nonempty := ⟨_,hv⟩
  have e : 2/5 ≤ optimal l τ 0 r 1 x y z 0 := (attained h).2 ⟨_,hv,rfl⟩
  have k := (refined (by norm_num [l]) h).1
  have a : tightened l τ 0 r 1 x y z 0 ≤ 2/5 := by
    apply le_trans (min_le_right _ _)
    norm_num [l,τ,r,x,y,z,max_def,min_def]
  refine ⟨le_antisymm (k.trans a) e,le_antisymm a (e.trans k),?_⟩
  norm_num [upper,l,τ,r,x,y,z,lt_min_iff,max_def]
  rw [← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 22)]; apply Real.lt_sqrt_of_sq_lt; norm_num

def ordered (l τ ρ r u t x y z w : ℝ) :=
  t ≤ optimal l τ ρ r u x y z w ∧
  optimal l τ ρ r u x y z w ≤ tightened l τ ρ r u x y z w ∧
  tightened l τ ρ r u x y z w ≤ upper l τ ρ r u x y z w ∧
  upper l τ ρ r u x y z w ≤ t+width l τ ρ r u t

theorem onEvent {l τ ρ r u t a b c x y z w : ℝ} (hl : 0 < l) (h : model l τ ρ t a b c)
    (hx : |x-t*a| ≤ r) (hy : |y-t*b| ≤ r)
    (hz : |z-c| ≤ r) (hw : |w-t| ≤ u) : ordered l τ ρ r u t x y z w := by
  have e : (feasible l τ ρ r u x y z w).Nonempty := ⟨(t,a,b,c),h,hx,hy,hz,hw⟩
  have k := refined hl e
  have a1 := (sandwich hl h hx hy hz hw).1
  obtain ⟨ht,hu,ha,_,hb,_,hc,_⟩ := h
  exact ⟨a1,k.1,k.2,(closedForm hl ha hb ht hu hc hx hy hz hw).2⟩

open Classical in
def jointRisk {n m : ℕ} (p : Triple → ℝ) (q : Pair → ℝ) (l τ ρ r u t : ℝ) :=
  mean (joint (iid n p) (iid m q)) (fun s =>
    if ordered l τ ρ r u t (avg X s.1) (avg Y s.1) (avg Z s.1) (avg W s.2)
    then (0:ℝ) else 1)

theorem simultaneous (n m : ℕ) (p : Triple → ℝ) (q : Pair → ℝ)
    (l τ ρ r u t a b c α : ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    (hx : mean p X = t*a) (hy : mean p Y = t*b)
    (hz : mean p Z = c) (hw : mean q W = t)
    (sx : ∀ i, X i ^ 2 = 1) (sy : ∀ i, Y i ^ 2 = 1)
    (sz : ∀ i, Z i ^ 2 = 1) (sw : ∀ i, W i ^ 2 = 1)
    (hl : 0 < l) (hmodel : model l τ ρ t a b c) (hr : 0 < r) (hu' : 0 < u) (hα : 0 < α)
    (hn : (0 < n ∧ exp (-(n*r^2/2)) ≤ α/8)) (hm : (m=0 ∧ τ ≤ u) ∨ (0 < m ∧ exp (-(m*u^2/2)) ≤ α/8)) :
    jointRisk (n:=n) (m:=m) p q l τ ρ r u t ≤ α := by
  have ht := hmodel.1
  have hu := hmodel.2.1
  have kn : 0 < n ∧ exp (-(n*r^2/2)) ≤ α/4/2 := ⟨hn.1,by linarith [hn.2]⟩
  have km : (m=0 ∧ |t| ≤ u) ∨ (0 < m ∧ exp (-(m*u^2/2)) ≤ α/4/2) := by
    rw [abs_of_nonneg ht]
    exact hm.imp (fun h => ⟨h.1,hu.trans h.2⟩) (fun h => ⟨h.1,by linarith [h.2]⟩)
  let F := fun x : Fin n → Triple => miss X (t*a) r x + miss Y (t*b) r x + miss Z c r x
  let G := fun y : Fin m → Pair => miss W t u y
  have few : mean (iid n p) F + mean (iid m q) G ≤ α := by
    have m1 := tailBound n p X _ r (α/4) hp sp hx sx hr (by positivity) (Or.inr kn)
    have m2 := tailBound n p Y _ r (α/4) hp sp hy sy hr (by positivity) (Or.inr kn)
    have m3 := tailBound n p Z _ r (α/4) hp sp hz sz hr (by positivity) (Or.inr kn)
    have m4 := tailBound m q W _ u (α/4) hq sq hw sw hu' (by positivity) km
    simp only [mean,F,G,mul_add,sum_add_distrib] at *
    linarith
  rw [← combine _ _ F G (by rw [total,sp,one_pow]) (by rw [total,sq,one_pow])] at few
  refine le_trans ?_ few
  unfold jointRisk mean
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (prod_nonneg fun i _ => hp (x i)) (prod_nonneg fun i _ => hq (y i)))
  dsimp only [F,G,miss]
  split_ifs with h <;> norm_num
  exact (h (onEvent hl hmodel (by assumption) (by assumption) (by assumption) (by assumption))).elim

theorem optimizedCoverage (n m : ℕ) (l τ ρ t a b z α : ℝ)
    (hl : 0 < l) (h : model l τ ρ t a b z) (hu : τ ≤ 1/2)
    (hα : 0 < α) (hα' : α < 1) (hn : 0 < n) :
    jointRisk (n:=n) (m:=m) (routine t a b z) (audit t)
      l τ ρ (cutoff n α) (cutoff m α) t ≤ α := by
  have hp := routinePos h hu
  have hq (i : Pair) : 0 ≤ audit t i := by linarith [auditBase h.1 (h.2.1.trans hu) i]
  obtain ⟨hr,er⟩ := cutoffSpec α hα hα' n hn
  refine simultaneous n m _ _ l τ ρ _ _ t a b z α hp (routineTotal _ _ _ _) hq (auditTotal _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl h hr ?_ hα ⟨hn,er⟩ ?_
  · simp [mean,routine,X,bit,Fintype.sum_prod_type]
    ring
  · simp [mean,routine,Y,bit,Fintype.sum_prod_type]
    ring
  · simp [mean,routine,Z,bit,Fintype.sum_prod_type]
    ring
  · simp [mean,audit,W,bit,Fintype.sum_prod_type]
    ring
  · intro o; simp [X,bit]
  · intro o; simp [Y,bit]
  · intro o; simp [Z,bit]
  · intro o; simp [W,bit]
  · rcases Nat.eq_zero_or_pos m with e|e
    · simp [e,cutoff]
    exact (cutoffSpec α hα hα' m e).1
  rcases Nat.eq_zero_or_pos m with e|e
  · left
    exact ⟨e,by simp [e,cutoff]; linarith⟩
  exact Or.inr ⟨e,(cutoffSpec α hα hα' m e).2⟩
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Real

def root (L D : ℝ) := (sqrt (D^2+4*L)-D)/2
theorem rootInfo {L D : ℝ} (hp : 0 < L) :
    0 < root L D ∧ root L D * (root L D+D) = L := by
  unfold root
  have u : D^2 < D^2+4*L := by linarith
  constructor
  · linarith [Real.lt_sqrt_of_sq_lt u]
  · nlinarith [Real.sq_sqrt (by positivity : 0 ≤ D^2+4*L)]

theorem rootLower {L D a b : ℝ} (hp : 0 < L) (hd : 0 ≤ D) (ha : 0 ≤ a)
    (h : L ≤ a*b) (e : b ≤ a+D) : root L D ≤ a := by
  obtain ⟨p,k⟩ := rootInfo (D:=D) hp
  by_contra! w
  nlinarith [mul_le_mul_of_nonneg_left e ha, mul_nonneg (sub_nonneg.mpr w.le) hd]

theorem mix {a b A B D L : ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (he : |a-b| ≤ D) (hf : |A-B| ≤ D) (hx : a*b ≤ L) (hy : L ≤ A*B) :
    ∃ c d, a ≤ c ∧ c ≤ A ∧ b ≤ d ∧ d ≤ B ∧ |c-d| ≤ D ∧ c*d = L := by
  let f := fun t : ℝ => ((1-t)*a+t*A)*((1-t)*b+t*B)
  have cont : Continuous f := by unfold f; fun_prop
  obtain ⟨t,⟨ht,hu⟩,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    cont.continuousOn (show L ∈ Set.Icc (f 0) (f 1) by simpa [f] using And.intro hx hy)
  refine ⟨(1-t)*a+t*A,(1-t)*b+t*B,by nlinarith,by nlinarith,by nlinarith,by nlinarith,?_,eq⟩
  rw [abs_le] at he hf ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left he.1 (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left hf.1 ht]
  · linarith [mul_le_mul_of_nonneg_left he.2 (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left hf.2 ht]

theorem fill {a b P Q D L : ℝ}
    (hd : 0 ≤ D) (hp : 0 < L) (ha : a ≤ P) (hb : b ≤ Q) (he : |a-b| ≤ D)
    (hx : a*b ≤ L) (hy : L ≤ P*Q)
    (hk : root L D ≤ P) (hg : root L D ≤ Q) :
    ∃ c d, a ≤ c ∧ c ≤ P ∧ b ≤ d ∧ d ≤ Q ∧ |c-d| ≤ D ∧ c*d = L := by
  obtain ⟨pk,ek⟩ := rootInfo (D:=D) hp
  have h1 : a ≤ min P (Q+D) := le_min ha (by linarith [(abs_le.mp he).2])
  have h2 : b ≤ min Q (P+D) := le_min hb (by linarith [(abs_le.mp he).1])
  have h3 : |min P (Q+D)-min Q (P+D)| ≤ D := by
    rw [abs_le]
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  have h4 : L ≤ min P (Q+D)*min Q (P+D) := by
    have p := mul_le_mul hk (add_le_add_left hk D) (by positivity) (pk.le.trans hk)
    have q := mul_le_mul hg (add_le_add_left hg D) (by positivity) (pk.le.trans hg)
    simp only [min_def]
    split_ifs <;> nlinarith
  obtain ⟨c,d,u,v,w,y,h,e⟩ := mix h1 h2 he h3 hx h4
  exact ⟨c,d,u,v.trans (min_le_left _ _),w,y.trans (min_le_left _ _),h,e⟩

theorem capProduct {s L X Y : ℝ} (hs : 0 < s) (hp : 0 < L)
    (hl : L ≤ 1/4) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : s ≤ min X Y/(2*L)) (he : s ≤ sqrt (X*Y/L)) :
    L ≤ min (1/2) (X/s)*min (1/2) (Y/s) := by
  have b := le_min_iff.mp ((le_div_iff₀ (by positivity : 0 < 2*L)).mp hc)
  have e : s^2 ≤ X*Y/L := by
    simpa only [sq_sqrt (show 0 ≤ X*Y/L by positivity)] using pow_le_pow_left₀ hs.le he 2
  have u : 2*L ≤ X/s := (le_div_iff₀ hs).mpr (by linarith [b.1])
  have v : 2*L ≤ Y/s := (le_div_iff₀ hs).mpr (by linarith [b.2])
  have w : L ≤ X/s*(Y/s) := by
    rw [div_mul_div_comm,le_div_iff₀ (by positivity : 0 < s*s)]
    linarith [(le_div_iff₀ hp).mp e]
  simp only [min_def]
  split_ifs <;> linarith

def lowerMean (l t s a : ℝ) := max l (t*a/s)
theorem squeezeMean {l t s a x r : ℝ} (hl : 0 < l) (ha : l ≤ a) (hu : a ≤ 1/2)
    (_ht : 0 ≤ t) (hs : 0 < s) (h : t ≤ s)
    (hx : |x-t*a| ≤ r) (hv : s ≤ (x+r)/l) :
    l ≤ lowerMean l t s a ∧ lowerMean l t s a ≤ a ∧
    lowerMean l t s a ≤ min (1/2) ((x+r)/s) ∧ x-r ≤ s*lowerMean l t s a := by
  rw [abs_le] at hx
  have e : lowerMean l t s a ≤ a := max_le ha ((div_le_iff₀ hs).mpr (by nlinarith))
  refine ⟨le_max_left _ _,e,le_min (e.trans hu) ?_,?_⟩
  · apply max_le
    · exact (le_div_iff₀ hs).mpr (by linarith [(le_div_iff₀ hl).mp hv])
    · exact div_le_div_of_nonneg_right (by linarith) hs.le
  · have u : t*a/s ≤ lowerMean l t s a := le_max_right _ _
    linarith [(div_le_iff₀ hs).mp u]

theorem squeezeDiff {l t s a b D : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (h : t ≤ s)
    (he : |a-b| ≤ D) : |lowerMean l t s a-lowerMean l t s b| ≤ D := by
  have hd := (abs_nonneg _).trans he
  have p : |t*a/s-t*b/s| ≤ D := by
    rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_nonneg ht,abs_of_pos hs,div_le_iff₀ hs]
    exact (mul_le_mul h he (abs_nonneg _) hs.le).trans_eq (mul_comm _ _)
  rw [abs_le] at p ⊢
  simp only [lowerMean,max_def]
  split_ifs <;> constructor <;> linarith

theorem cellSides {a b c : ℝ} (hc : ∀ i j, 0 ≤ (1+bit i*a+bit j*b+bit i*bit j*c)/4) :
    a+b ≤ 1+c ∧ |a-b| ≤ 1-c := by
  have u := hc false false
  have v := hc true false
  have w := hc false true
  simp [bit] at u v w
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem cellBack {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b ≤ 1+c) (e : |a-b| ≤ 1-c) :
    ∀ i j, 0 ≤ (1+bit i*a+bit j*b+bit i*bit j*c)/4 := by
  rw [abs_le] at e
  intro i j
  cases i <;> cases j <;> simp [bit] <;> linarith

theorem repair {l ρ z r a b c P Q : ℝ}
    (hl : 0 < l) (hr : 0 ≤ ρ) (ha : l ≤ a) (hb : l ≤ b)
    (hP : a ≤ P) (hQ : b ≤ Q) (up : P ≤ 1/2) (uq : Q ≤ 1/2)
    (hs : a+b ≤ 1+c) (he : |a-b| ≤ 1-c) (hz : |z-c| ≤ r)
    (hu : a*b ≤ c+ρ)
    (hp : max (l^2) (z-r-ρ) ≤ P*Q)
    (hk : root (max (l^2) (z-r-ρ)) (1-(z-r)) ≤ P)
    (hg : root (max (l^2) (z-r-ρ)) (1-(z-r)) ≤ Q) :
    ∃ A B C, a ≤ A ∧ A ≤ P ∧ b ≤ B ∧ B ≤ Q ∧ |z-C| ≤ r ∧
      |C-A*B| ≤ ρ ∧ A+B ≤ 1+C ∧ |A-B| ≤ 1-C := by
  rw [abs_le] at hz
  have h0 : l^2 ≤ a*b := by nlinarith [mul_le_mul ha hb hl.le (hl.le.trans ha)]
  rcases le_total (z-r-ρ) (a*b) with h|h
  · refine ⟨a,b,min c (a*b+ρ),le_rfl,hP,le_rfl,hQ,?_⟩
    rw [abs_le,abs_le]
    have pa := mul_nonneg (hl.le.trans ha) (hl.le.trans hb)
    simp only [min_def]
    split <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
  have hd : |a-b| ≤ 1-(z-r) := by linarith
  have m : 0 < max (l^2) (z-r-ρ) := lt_of_lt_of_le (pow_pos hl 2) (le_max_left _ _)
  obtain ⟨A,B,h1,h2,h3,h4,h5,h6⟩ :=
    fill ((abs_nonneg _).trans hd) m hP hQ hd (h.trans (le_max_right _ _)) hp hk hg
  rw [max_eq_right (h0.trans h)] at h6
  refine ⟨A,B,z-r,h1,h2,h3,h4,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩,?_,h5⟩
  linarith [sq_nonneg l]

def endpoint (l τ ρ r u x y z w : ℝ) :=
  min (tightened l τ ρ r u x y z w)
    (min (max 0 (x+r)) (max 0 (y+r)) / root (max (l^2) (z-r-ρ)) (1-(z-r)))

theorem endpointUpper {l τ ρ r u x y z w : ℝ} (hl : 0 < l)
    (h : (feasible l τ ρ r u x y z w).Nonempty) :
    optimal l τ ρ r u x y z w ≤ endpoint l τ ρ r u x y z w := by
  refine le_min (refined hl h).1 ?_
  obtain ⟨⟨t,a,b,c⟩,hv,e⟩ := (attained h).1
  change model l τ ρ t a b c ∧ |x-t*a| ≤ r ∧ |y-t*b| ≤ r ∧ |z-c| ≤ r ∧ _ at hv
  obtain ⟨⟨ht,_,ha,_,hb,_,hc,cell⟩,hx,hy,hz,_⟩ := hv
  have ed := (cellSides cell).2
  have pn := (abs_nonneg _).trans ed
  rw [abs_le] at hx hy hz hc ed
  have hD : 0 ≤ 1-(z-r) := by linarith
  have hL : 0 < max (l^2) (z-r-ρ) := lt_of_lt_of_le (pow_pos hl 2) (le_max_left _ _)
  have k : max (l^2) (z-r-ρ) ≤ a*b :=
    max_le (by nlinarith [mul_le_mul ha hb hl.le (hl.le.trans ha)]) (by linarith)
  have f := rootLower hL hD (hl.le.trans ha) k (by linarith)
  have g := rootLower hL hD (hl.le.trans hb) (k.trans_eq (mul_comm _ _)) (by linarith)
  rw [← e,le_div_iff₀ (rootInfo (D:=1-(z-r)) hL).1]
  exact le_min ((mul_le_mul_of_nonneg_left f ht).trans (le_max_of_le_right (by linarith)))
    ((mul_le_mul_of_nonneg_left g ht).trans (le_max_of_le_right (by linarith)))

/-- The explicit endpoint on page 4 is attained whenever the original
constraints are consistent. No extra positivity assumption on z is needed. -/
theorem exactEndpoint {l τ ρ r u x y z w : ℝ} (hl : 0 < l)
    (h : (feasible l τ ρ r u x y z w).Nonempty) :
    optimal l τ ρ r u x y z w = endpoint l τ ρ r u x y z w := by
  apply le_antisymm (endpointUpper hl h)
  obtain ⟨⟨t,a,b,c⟩,hv⟩ := h
  have ne : (feasible l τ ρ r u x y z w).Nonempty := ⟨_,hv⟩
  have best := attained ne
  have et : t ≤ optimal l τ ρ r u x y z w := best.2 ⟨_,hv,rfl⟩
  let s := endpoint l τ ρ r u x y z w
  have hts : t ≤ s := et.trans (endpointUpper hl ne)
  change model l τ ρ t a b c ∧ |x-t*a| ≤ r ∧ |y-t*b| ≤ r ∧ |z-c| ≤ r ∧ |w-t| ≤ u at hv
  obtain ⟨⟨ht,_,ha,ha',hb,hb',hc,cell⟩,hx,hy,hz,hw⟩ := hv
  rcases eq_or_lt_of_le (ht.trans hts) with e|hs
  · change s ≤ _
    exact e.symm.le.trans (ht.trans et)
  have px := (mul_nonneg ht (hl.le.trans ha)).trans (show t*a ≤ x+r by linarith [(abs_le.mp hx).1])
  have py := (mul_nonneg ht (hl.le.trans hb)).trans (show t*b ≤ y+r by linarith [(abs_le.mp hy).1])
  have pw : 0 ≤ w+u := by linarith [(abs_le.mp hw).1]
  have bound : s ≤ endpoint l τ ρ r u x y z w := le_rfl
  simp only [endpoint,tightened,upper,max_eq_right px,max_eq_right py,max_eq_right pw,le_min_iff] at bound
  obtain ⟨⟨⟨⟨hst,hsw⟩,⟨hxl,hyl⟩,hsq⟩,hcap⟩,hroot⟩ := bound
  have hr := (abs_nonneg _).trans hc
  have hL : 0 < max (l^2) (z-r-ρ) := lt_of_lt_of_le (pow_pos hl 2) (le_max_left _ _)
  have hab : max (l^2) (z-r-ρ) ≤ a*b := max_le
    (by nlinarith [mul_le_mul ha hb hl.le (hl.le.trans ha)])
    (by linarith [(abs_le.mp hz).2,(abs_le.mp hc).2])
  have hq : max (l^2) (z-r-ρ) ≤ 1/4 :=
    hab.trans ((mul_le_mul ha' hb' (hl.le.trans hb) (by norm_num)).trans (by norm_num))
  have pc := capProduct hs hL hq px py hcap hsq
  obtain ⟨hc1,hc2⟩ := cellSides cell
  have hd : 0 ≤ 1-(z-r) := by linarith [(abs_nonneg _).trans hc2,(abs_le.mp hz).2]
  have kr := rootLower hL hd (hl.le.trans ha) hab (by linarith [(abs_le.mp hc2).1,(abs_le.mp hz).2])
  have kb := le_min_iff.mp ((le_div_iff₀ (rootInfo (D:=1-(z-r)) hL).1).mp hroot)
  have kp := le_min (kr.trans ha') ((le_div_iff₀ hs).mpr ((mul_comm _ _).le.trans kb.1))
  have kq := le_min (kr.trans ha') ((le_div_iff₀ hs).mpr ((mul_comm _ _).le.trans kb.2))
  obtain ⟨al,au,ap,ax⟩ := squeezeMean hl ha ha' ht hs hts hx hxl
  obtain ⟨bl,bu,bq,by'⟩ := squeezeMean hl hb hb' ht hs hts hy hyl
  have prod := mul_le_mul au bu (hl.le.trans bl) (hl.le.trans ha)
  obtain ⟨A,B,C,a1,a2,b1,b2,c1,c2,c3,c4⟩ :=
    repair hl hr al bl ap bq (min_le_left _ _) (min_le_left _ _)
      ((add_le_add au bu).trans hc1) (squeezeDiff ht hs hts hc2) hz
      (prod.trans (by linarith [(abs_le.mp hc).1])) pc kp kq
  refine best.2 ⟨(s,A,B,C),?_,rfl⟩
  have ma := al.trans a1
  have mb := bl.trans b1
  refine ⟨⟨hs.le,hst,ma,a2.trans (min_le_left _ _),mb,b2.trans (min_le_left _ _),c2,
    cellBack (hl.le.trans ma) (hl.le.trans mb) c3 c4⟩,?_,?_,c1,?_⟩
  · change |x-s*A| ≤ r
    have lo := ax.trans (mul_le_mul_of_nonneg_left a1 hs.le)
    have hi := (le_div_iff₀ hs).mp (a2.trans (min_le_right _ _))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · change |y-s*B| ≤ r
    have lo := by'.trans (mul_le_mul_of_nonneg_left b1 hs.le)
    have hi := (le_div_iff₀ hs).mp (b2.trans (min_le_right _ _))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · change |w-s| ≤ u
    exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hw).2]⟩
open Finset
def orderedDirect (l τ ρ r u t x y z w : ℝ) :=
  t ≤ endpoint l τ ρ r u x y z w ∧
  endpoint l τ ρ r u x y z w ≤ tightened l τ ρ r u x y z w ∧
  tightened l τ ρ r u x y z w ≤ upper l τ ρ r u x y z w ∧
  upper l τ ρ r u x y z w ≤ t+width l τ ρ r u t

theorem onEventDirect {l τ ρ r u t a b c x y z w : ℝ} (hl : 0 < l) (h : model l τ ρ t a b c)
    (hx : |x-t*a| ≤ r) (hy : |y-t*b| ≤ r)
    (hz : |z-c| ≤ r) (hw : |w-t| ≤ u) : orderedDirect l τ ρ r u t x y z w := by
  have e : (feasible l τ ρ r u x y z w).Nonempty := ⟨(t,a,b,c),h,hx,hy,hz,hw⟩
  unfold orderedDirect
  rw [← exactEndpoint hl e]
  have k := refined hl e
  have a1 := (sandwich hl h hx hy hz hw).1
  obtain ⟨ht,hu,ha,_,hb,_,hc,_⟩ := h
  exact ⟨a1,k.1,k.2,(closedForm hl ha hb ht hu hc hx hy hz hw).2⟩

open Classical in
def jointRiskDirect {n m : ℕ} (p : Triple → ℝ) (q : Pair → ℝ) (l τ ρ r u t : ℝ) :=
  mean (joint (iid n p) (iid m q)) (fun s =>
    if orderedDirect l τ ρ r u t (avg X s.1) (avg Y s.1) (avg Z s.1) (avg W s.2)
    then (0:ℝ) else 1)

theorem simultaneousDirect (n m : ℕ) (p : Triple → ℝ) (q : Pair → ℝ)
    (l τ ρ r u t a b c α : ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    (hx : mean p X = t*a) (hy : mean p Y = t*b)
    (hz : mean p Z = c) (hw : mean q W = t)
    (sx : ∀ i, X i ^ 2 = 1) (sy : ∀ i, Y i ^ 2 = 1)
    (sz : ∀ i, Z i ^ 2 = 1) (sw : ∀ i, W i ^ 2 = 1)
    (hl : 0 < l) (hmodel : model l τ ρ t a b c) (hr : 0 < r) (hu' : 0 < u) (hα : 0 < α)
    (hn : (0 < n ∧ exp (-(n*r^2/2)) ≤ α/8)) (hm : (m=0 ∧ τ ≤ u) ∨ (0 < m ∧ exp (-(m*u^2/2)) ≤ α/8)) :
    jointRiskDirect (n:=n) (m:=m) p q l τ ρ r u t ≤ α := by
  have ht := hmodel.1
  have hu := hmodel.2.1
  have kn : 0 < n ∧ exp (-(n*r^2/2)) ≤ α/4/2 := ⟨hn.1,by linarith [hn.2]⟩
  have km : (m=0 ∧ |t| ≤ u) ∨ (0 < m ∧ exp (-(m*u^2/2)) ≤ α/4/2) := by
    rw [abs_of_nonneg ht]
    exact hm.imp (fun h => ⟨h.1,hu.trans h.2⟩) (fun h => ⟨h.1,by linarith [h.2]⟩)
  let F := fun x : Fin n → Triple => miss X (t*a) r x + miss Y (t*b) r x + miss Z c r x
  let G := fun y : Fin m → Pair => miss W t u y
  have few : mean (iid n p) F + mean (iid m q) G ≤ α := by
    have m1 := tailBound n p X _ r (α/4) hp sp hx sx hr (by positivity) (Or.inr kn)
    have m2 := tailBound n p Y _ r (α/4) hp sp hy sy hr (by positivity) (Or.inr kn)
    have m3 := tailBound n p Z _ r (α/4) hp sp hz sz hr (by positivity) (Or.inr kn)
    have m4 := tailBound m q W _ u (α/4) hq sq hw sw hu' (by positivity) km
    simp only [mean,F,G,mul_add,sum_add_distrib] at *
    linarith
  rw [← combine _ _ F G (by rw [total,sp,one_pow]) (by rw [total,sq,one_pow])] at few
  refine le_trans ?_ few
  unfold jointRiskDirect mean
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (prod_nonneg fun i _ => hp (x i)) (prod_nonneg fun i _ => hq (y i)))
  dsimp only [F,G,miss]
  split_ifs with h <;> norm_num
  exact (h (onEventDirect hl hmodel (by assumption) (by assumption) (by assumption) (by assumption))).elim

theorem explicitCoverage (n m : ℕ) (l τ ρ t a b z α : ℝ)
    (hl : 0 < l) (h : model l τ ρ t a b z) (hu : τ ≤ 1/2)
    (hα : 0 < α) (hα' : α < 1) (hn : 0 < n) :
    jointRiskDirect (n:=n) (m:=m) (routine t a b z) (audit t)
      l τ ρ (cutoff n α) (cutoff m α) t ≤ α := by
  have hp := routinePos h hu
  have hq (i : Pair) : 0 ≤ audit t i := by linarith [auditBase h.1 (h.2.1.trans hu) i]
  obtain ⟨hr,er⟩ := cutoffSpec α hα hα' n hn
  refine simultaneousDirect n m _ _ l τ ρ _ _ t a b z α hp (routineTotal _ _ _ _) hq (auditTotal _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl h hr ?_ hα ⟨hn,er⟩ ?_
  · simp [mean,routine,X,bit,Fintype.sum_prod_type]
    ring
  · simp [mean,routine,Y,bit,Fintype.sum_prod_type]
    ring
  · simp [mean,routine,Z,bit,Fintype.sum_prod_type]
    ring
  · simp [mean,audit,W,bit,Fintype.sum_prod_type]
    ring
  · intro o; simp [X,bit]
  · intro o; simp [Y,bit]
  · intro o; simp [Z,bit]
  · intro o; simp [W,bit]
  · rcases Nat.eq_zero_or_pos m with e|e
    · simp [e,cutoff]
    exact (cutoffSpec α hα hα' m e).1
  rcases Nat.eq_zero_or_pos m with e|e
  · left
    exact ⟨e,by simp [e,cutoff]; linarith⟩
  exact Or.inr ⟨e,(cutoffSpec α hα hα' m e).2⟩
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Real

def low (l s r x : ℝ) := max l ((x-r)/s)
def high (s r x : ℝ) := if s = 0 then 1/2 else min (1/2) ((x+r)/s)
theorem bands {l s r x a : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    (l ≤ a ∧ a ≤ 1/2 ∧ |x-s*a| ≤ r) ↔
    ((s = 0 → |x| ≤ r) ∧ low l s r x ≤ a ∧ a ≤ high s r x) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    simp [low,high,max_eq_left hl.le,and_comm,and_left_comm]
  simp only [low,high,ite_eq_right h.ne',max_le_iff,le_min_iff,div_le_iff₀ h,le_div_iff₀ h,abs_le]
  constructor
  · rintro ⟨ha,hu,p,q⟩
    exact ⟨fun e => (h.ne' e).elim,⟨ha,by linarith⟩,hu,by linarith⟩
  rintro ⟨_,⟨ha,p⟩,hu,q⟩
  exact ⟨ha,hu,by linarith,by linarith⟩

def fits (l ρ z r a b P Q : ℝ) :=
  let D := 1-(z-r)
  let L := max (l^2) (z-r-ρ)
  let A := max a (b-D)
  let B := max b (a-D)
  0 ≤ D ∧ A ≤ P ∧ B ≤ Q ∧ A+B ≤ 1+(z+r) ∧ A*B ≤ z+r+ρ ∧
    L ≤ P*Q ∧ root L D ≤ P ∧ root L D ≤ Q

theorem box {l ρ z r a b P Q : ℝ} (hl : 0 < l) (hr : 0 ≤ ρ) (rr : 0 ≤ r)
    (ha : l ≤ a) (hb : l ≤ b) (up : P ≤ 1/2) (uq : Q ≤ 1/2) :
    (∃ x y c, a ≤ x ∧ x ≤ P ∧ b ≤ y ∧ y ≤ Q ∧ |z-c| ≤ r ∧
      |c-x*y| ≤ ρ ∧ x+y ≤ 1+c ∧ |x-y| ≤ 1-c) ↔ fits l ρ z r a b P Q := by
  let D := 1-(z-r)
  let L := max (l^2) (z-r-ρ)
  let A := max a (b-D)
  let B := max b (a-D)
  have ax : a ≤ A := le_max_left _ _
  have by' : b ≤ B := le_max_left _ _
  have ap := hl.le.trans (ha.trans ax)
  have bp := hl.le.trans (hb.trans by')
  have lp : 0 < L := lt_of_lt_of_le (pow_pos hl 2) (le_max_left _ _)
  constructor
  · rintro ⟨x,y,c,hx,ux,hy,uy,hz,hc,h1,h2⟩
    rw [abs_le] at hz hc h2
    have xa : A ≤ x := max_le hx (by unfold D; linarith)
    have yb : B ≤ y := max_le hy (by unfold D; linarith)
    have xp := ap.trans xa
    have yp := bp.trans yb
    have hd : 0 ≤ D := by unfold D; linarith
    have prod : L ≤ x*y := max_le
      (by nlinarith [mul_le_mul (ha.trans hx) (hb.trans hy) hl.le xp]) (by linarith)
    refine ⟨hd,xa.trans ux,yb.trans uy,?_,?_,prod.trans (mul_le_mul ux uy yp (xp.trans ux)),?_,?_⟩
    · change A+B ≤ _
      linarith
    · exact (mul_le_mul xa yb bp xp).trans (by linarith)
    · exact (rootLower lp hd xp prod (by unfold D; linarith)).trans ux
    · rw [mul_comm] at prod
      exact (rootLower lp hd yp prod (by unfold D; linarith)).trans uy
  rintro ⟨hd,hP,hQ,h1,h2,h3,h4,h5⟩
  change A ≤ P at hP
  change B ≤ Q at hQ
  change A+B ≤ _ at h1
  change A*B ≤ _ at h2
  have au := hP.trans up
  have bu := hQ.trans uq
  change 0 ≤ D at hd
  have diff : |A-B| ≤ D := by
    unfold A B
    simp only [max_def]
    split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  have small : |A-B| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  let c := min (z+r) (1-|A-B|)
  have sum : A+B ≤ 1+c := by
    unfold c
    rw [min_def]
    split <;> linarith
  have tol : A*B ≤ c+ρ := by
    unfold c
    rw [min_def]
    split <;> nlinarith
  have side : |A-B| ≤ 1-c := by linarith [show c ≤ 1-|A-B| from min_le_right _ _]
  have obs : |z-c| ≤ r := by
    unfold c
    unfold D at diff
    rw [min_def]
    split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨x,y,v,e,f,g,h,i,j,k,m⟩ :=
    repair hl hr (ha.trans ax) (hb.trans by') hP hQ up uq sum side obs tol h3 h4 h5
  exact ⟨x,y,v,ax.trans e,f,by'.trans g,h,i,j,k,m⟩

def test (l τ ρ r u x y z w s : ℝ) :=
  0 ≤ s ∧ s ≤ τ ∧ |w-s| ≤ u ∧ (s = 0 → |x| ≤ r) ∧ (s = 0 → |y| ≤ r) ∧
  fits l ρ z r (low l s r x) (low l s r y) (high s r x) (high s r y)

theorem testSpec {l τ ρ r u x y z w s : ℝ} (hl : 0 < l) (hr : 0 ≤ ρ) (rr : 0 ≤ r) :
    test l τ ρ r u x y z w s ↔ ∃ a b c, (s,a,b,c) ∈ feasible l τ ρ r u x y z w := by
  have cap (v : ℝ) : high s r v ≤ 1/2 := by unfold high; split; exact le_rfl; exact min_le_left _ _
  have bx := box (z:=z) hl hr rr (show l ≤ low l s r x from le_max_left _ _)
    (show l ≤ low l s r y from le_max_left _ _) (cap x) (cap y)
  constructor
  · rintro ⟨hs,ht,hw,hx,hy,k⟩
    obtain ⟨a,b,c,ha,ua,hb,ub,hz,hc,e,f⟩ := bx.mpr k
    obtain ⟨p,q,d⟩ := (bands hl hs).mpr ⟨hx,ha,ua⟩
    obtain ⟨v,g,j⟩ := (bands hl hs).mpr ⟨hy,hb,ub⟩
    exact ⟨a,b,c,⟨hs,ht,p,q,v,g,hc,cellBack (hl.le.trans p) (hl.le.trans v) e f⟩,d,j,hz,hw⟩
  rintro ⟨a,b,c,⟨hs,ht,p,q,v,g,hc,cell⟩,d,j,hz,hw⟩
  obtain ⟨hx,ha,ua⟩ := (bands (s:=s) (x:=x) (a:=a) (r:=r) hl hs).mp ⟨p,q,d⟩
  obtain ⟨hy,hb,ub⟩ := (bands (s:=s) (x:=y) (a:=b) (r:=r) hl hs).mp ⟨v,g,j⟩
  exact ⟨hs,ht,hw,hx,hy,bx.mp ⟨a,b,c,ha,ua,hb,ub,hz,hc,cellSides cell⟩⟩

theorem compatible {l τ ρ r u x y z w : ℝ} (hl : 0 < l) (hr : 0 ≤ ρ) (rr : 0 ≤ r) :
    (feasible l τ ρ r u x y z w).Nonempty ↔
      test l τ ρ r u x y z w (endpoint l τ ρ r u x y z w) := by
  rw [testSpec hl hr rr]
  constructor
  · intro h
    rw [← exactEndpoint hl h]
    obtain ⟨⟨s,a,b,c⟩,hv,e⟩ := (attained h).1
    rw [← e]
    exact ⟨a,b,c,hv⟩
  rintro ⟨a,b,c,h⟩
  exact ⟨(_,a,b,c),h⟩

open Classical in
theorem exactRule {l τ ρ r u x y z w : ℝ} (hl : 0 < l) (hr : 0 ≤ ρ) (rr : 0 ≤ r) :
    optimal l τ ρ r u x y z w =
      if test l τ ρ r u x y z w (endpoint l τ ρ r u x y z w)
      then endpoint l τ ρ r u x y z w else τ := by
  split
  next h => exact exactEndpoint hl ((compatible hl hr rr).mpr h)
  next h =>
    have h0 := mt (compatible hl hr rr).mp h
    simp [optimal,h0]
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real
def oddsOf (s : ℝ) := (1+s)/(1-s)
def tolerance (τ ε : ℝ) := ε*(1-τ)^2/(2-ε*(1-τ))
def allowance (l τ ρ δ : ℝ) := (δ*l^2-2*τ*ρ)/(2*(l+τ))
def enough (k : ℕ) (α v : ℝ) := 0 < k ∧ 0 < v ∧ 2*log (8/α)/v^2 ≤ (k:ℝ)

theorem oddsGap {s t : ℝ} (ht : t < 1) (hs : s < 1) :
    oddsOf s - oddsOf t = 2*(s-t)/((1-s)*(1-t)) := by
  have p : 0 < 1-t := by linarith
  have q : 0 < 1-s := by linarith
  unfold oddsOf
  field_simp
  ring

theorem oddsSafe {s t τ ε : ℝ} (ht : t ≤ s) (hs : s ≤ τ) (hu : τ ≤ 1/2)
    (he : 0 < ε) (hp : 0 < 2-ε*(1-τ)) (hd : s-t ≤ tolerance τ ε) :
    oddsOf t ≤ oddsOf s ∧ oddsOf s ≤ oddsOf t + ε := by
  have ps : 0 < 1-s := by linarith
  have pt : 0 < 1-t := by linarith
  have pτ : 0 < 1-τ := by linarith
  have h := (le_div_iff₀ hp).mp hd
  have h1 : (1-τ)*(1-τ+(s-t)) ≤ (1-s)*(1-t) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) ps.le
  have h2 := mul_le_mul_of_nonneg_left h1 he.le
  have e := oddsGap (show t < 1 by linarith) (show s < 1 by linarith)
  have lo : 0 ≤ 2*(s-t)/((1-s)*(1-t)) := div_nonneg (by linarith) (by positivity)
  have hi : 2*(s-t)/((1-s)*(1-t)) ≤ ε :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨by linarith,by linarith⟩

theorem sharpTolerance {d τ ε : ℝ} (hd : 0 ≤ d) (hu : τ ≤ 1/2) (hp : 0 < 2-ε*(1-τ)) :
    oddsOf τ - oddsOf (τ-d) ≤ ε ↔ d ≤ tolerance τ ε := by
  rw [oddsGap (by linarith) (by linarith),div_le_iff₀ (by
    exact mul_pos (by linarith) (by linarith)),tolerance,le_div_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem enoughCut {k : ℕ} {α v : ℝ} (h : enough k α v) : cutoff k α ≤ v := by
  obtain ⟨hk,hv,he⟩ := h
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [cutoff,ite_eq_right hk.ne']
  rw [sqrt_le_iff]
  exact ⟨hv.le,(div_le_iff₀ p).mpr (by linarith [(div_le_iff₀ (pow_pos hv 2)).mp he])⟩

theorem sampleWidth {n m : ℕ} {l τ ρ t α δ : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (hu : t ≤ τ)
    (hr : 0 ≤ ρ) (h : enough m α (δ/2) ∨ enough n α (allowance l τ ρ δ)) :
    width l τ ρ (cutoff n α) (cutoff m α) t ≤ δ := by
  unfold width
  rcases h with h|h
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith [enoughCut h]))
  apply (min_le_right _ _).trans
  have h1 := (le_div_iff₀ (show 0 < 2*(l+τ) by linarith)).mp (enoughCut h)
  have h2 : 0 ≤ cutoff n α := by unfold cutoff; split <;> positivity
  have h3 := mul_le_mul_of_nonneg_right hu (add_nonneg h2 hr)
  field_simp
  linarith

def reported {n m : ℕ} (l τ ρ α : ℝ) (s : Sample n m) :=
  oddsOf (endpoint l τ ρ (cutoff n α) (cutoff m α)
    (avg X s.1) (avg Y s.1) (avg Z s.1) (avg W s.2))

theorem gammaGuarantee (n m : ℕ) (l τ ρ t a b z α ε : ℝ)
    (hl : 0 < l) (h : model l τ ρ t a b z) (hu : τ ≤ 1/2)
    (hα : 0 < α) (hα' : α < 1) (hn : 0 < n) (he : 0 < ε)
    (hp : 0 < 2-ε*(1-τ))
    (plan : enough m α (tolerance τ ε/2) ∨ enough n α (allowance l τ ρ (tolerance τ ε))) :
    mean (joint (iid n (routine t a b z)) (iid m (audit t)))
      (fun s => fail (oddsOf t) (reported l τ ρ α s) ε) ≤ α := by
  have hw := sampleWidth hl h.1 h.2.1 ((abs_nonneg _).trans h.2.2.2.2.2.2.1) plan
  have p := routinePos h hu
  have q (i : Pair) : 0 ≤ audit t i := by linarith [auditBase h.1 (h.2.1.trans hu) i]
  refine le_trans ?_ (explicitCoverage n m l τ ρ t a b z α hl h hu hα hα' hn)
  unfold jointRiskDirect mean
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (prod_nonneg fun i _ => p (x i)) (prod_nonneg fun i _ => q (y i)))
  dsimp only
  split
  · rename_i ok
    obtain ⟨et,eb,bs,sw⟩ := ok
    have cap := (eb.trans bs).trans ((min_le_left _ _).trans (min_le_left τ _))
    have g := oddsSafe et cap hu he hp (by linarith [eb.trans (bs.trans sw)])
    exact le_of_eq (ite_eq_left g)
  unfold fail
  split <;> norm_num
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real
def inverseOdds (v : ℝ) := (v-1)/(v+1)
def budget (ε : ℝ) := 128*(ε/(2+ε))
def validOdds {n m : ℕ} (l τ ρ ε : ℝ) (G : Sample n m → ℝ) :=
  ∀ t a b z, model l τ ρ t a b z →
    mean (joint (iid n (routine t a b z)) (iid m (audit t)))
      (fun s => fail (oddsOf t) (G s) ε) ≤ 1/10

theorem inverseWidth {t y ε : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (he : 0 < ε)
    (hy : oddsOf t ≤ y) (hz : y ≤ oddsOf t + ε) :
    t ≤ inverseOdds y ∧ inverseOdds y ≤ t+ε/(2+ε) := by
  have h : 0 < 1-t := by linarith
  have p : 1 ≤ oddsOf t := (le_div_iff₀ h).mpr (by linarith)
  have q : 0 < y+1 := by linarith
  have u : 0 < 2+ε := by linarith
  have hy' := (div_le_iff₀ h).mp hy
  have hz' := (le_div_iff₀ h).mp (show y-ε ≤ (1+t)/(1-t) by unfold oddsOf at hz; linarith)
  unfold inverseOdds
  rw [le_div_iff₀ q,div_le_iff₀ q,add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ u]
  constructor
  · linarith
  have v : y-1-t*(y+1) ≤ ε := by nlinarith
  have w : y-1-t*(y+1) ≤ y-1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left w he.le]

theorem reduceOdds {n m : ℕ} {l τ ρ ε : ℝ} {G : Sample n m → ℝ}
    (hu : τ ≤ 1/2) (he : 0 < ε) (hg : validOdds l τ ρ ε G) :
    honest l τ ρ (ε/(2+ε)) (fun s => inverseOdds (G s)) := by
  intro t a b z h
  have p := routinePos h hu
  have q (i : Pair) : 0 ≤ audit t i := by linarith [auditBase h.1 (h.2.1.trans hu) i]
  refine le_trans ?_ (hg t a b z h)
  unfold loss mean
  apply sum_le_sum
  intro s _
  have pos : 0 ≤ joint (iid n (routine t a b z)) (iid m (audit t)) s :=
    mul_nonneg (prod_nonneg fun i _ => p _) (prod_nonneg fun i _ => q _)
  dsimp only [fail]
  split
  · exact mul_nonneg pos (by split <;> norm_num)
  rename_i bad
  split
  · rename_i good
    exact (bad (inverseWidth h.1 (h.2.1.trans hu) he good.1 good.2)).elim
  simp

theorem countBound {n : ℕ} {a b : ℝ} (hn : 0 < n) (ha : 0 < a)
    (h : a*(1/sqrt (n:ℝ)) ≤ b) :
    0 < b ∧ (a/b)^2 ≤ (n:ℝ) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : 0 < b := lt_of_lt_of_le (by positivity) h
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
  have w := (div_le_iff₀ hb).mpr (show a ≤ sqrt (n:ℝ)*b by linarith)
  exact ⟨hb,(pow_le_pow_left₀ (by positivity) w 2).trans (sq_sqrt p.le).le⟩

theorem necessaryCounts {n m : ℕ} {l τ ρ ε : ℝ} {G : Sample n m → ℝ}
    (hn : 0 < n) (hl : 0 < l) (hl' : l ≤ 1/8) (ht : 0 < τ)
    (hu : τ ≤ 1/2) (hc : 0 ≤ ρ) (he : 0 < ε) (hg : validOdds l τ ρ ε G) :
    τ ≤ budget ε ∨ (1/budget ε)^2 ≤ (m:ℝ) ∨
      (τ*ρ < budget ε*l^2 ∧ (1/(budget ε*l))^2 ≤ (n:ℝ) ∧
        (τ/(budget ε*l^2-τ*ρ))^2 ≤ (n:ℝ)) := by
  have h := reduceOdds hu he hg
  obtain ⟨pr,hr⟩ := resolution n τ ht
  obtain ⟨pv,hv⟩ := resolution m τ ht
  have h1 := firstPair hl hl' ht hu hc h pr pv hr hv
  have h2 := secondPair hl hl' ht hu hc h pr pv hr hv
  by_cases low : min τ (radius m τ) ≤ budget ε
  · rcases min_le_iff.mp low with e|e
    · exact Or.inl e
    rcases Nat.eq_zero_or_pos m with eq|pos
    · left
      simpa [eq,radius] using e
    right; left
    exact (countBound (b:=budget ε) pos (show (0:ℝ) < 1 by norm_num)
      (by simpa [radius,pos.ne'] using e)).2
  right; right
  have one : radius n τ / l ≤ budget ε := (min_le_iff.mp
    (show min (min τ (radius m τ)) (radius n τ/l) ≤ budget ε by unfold budget; linarith)).resolve_left low
  have two : τ*(ρ+radius n τ)/l^2 ≤ budget ε := (min_le_iff.mp
    (show min (min τ (radius m τ)) (τ*(ρ+radius n τ)/l^2) ≤ budget ε by unfold budget; linarith)).resolve_left low
  rw [radius,ite_eq_right hn.ne',div_le_iff₀ hl] at one
  rw [radius,ite_eq_right hn.ne',div_le_iff₀ (pow_pos hl 2)] at two
  have u := countBound hn (show (0:ℝ) < 1 by norm_num) (by simpa using one : 1*(1/sqrt (n:ℝ)) ≤ budget ε*l)
  have v := countBound hn ht (show τ*(1/sqrt (n:ℝ)) ≤ budget ε*l^2-τ*ρ by linarith)
  exact ⟨sub_pos.mp v.1,u.2,v.2⟩

theorem auditFloor {n m : ℕ} {G : Sample n m → ℝ} (hn : 0 < n)
    (hg : validOdds (1/8) (1/4) (1/250) (1/1000) G) : 245 ≤ m := by
  have k := necessaryCounts hn (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hg
  norm_num [budget] at k
  by_contra! hm
  have u : (m:ℝ) ≤ 244 := by exact_mod_cast (show m ≤ 244 by omega)
  linarith
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real
variable {S : Type} [Fintype S]
theorem cellTest {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : r^2 ≤ p*q) :
    6*r ≤ 9*p+q := by
  by_contra! e
  nlinarith [sq_nonneg (9*p-q),mul_pos (sub_pos.mpr e)
    (show 0 < 6*r+(9*p+q) by linarith)]

theorem affinityTest (p q r G : S → ℝ) (x y ε : ℝ) (gap : x+ε < y)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (h : ∀ i, r i^2 ≤ p i*q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (a : mean p (fun i => fail x (G i) ε) ≤ 1/10)
    (b : mean q (fun i => fail y (G i) ε) ≤ 1/10) :
    ∑ i, r i ≤ 3/5 := by
  have k : ∑ i, 6*r i ≤ ∑ i, (p i+q i+8*(p i*fail x (G i) ε + q i*fail y (G i) ε)) := by
    apply sum_le_sum
    intro i _
    have u := cellTest (hp i) (hq i) (h i)
    have v := cellTest (hq i) (hp i) ((h i).trans (mul_comm _ _).le)
    unfold fail
    split_ifs with e f <;> simp <;> linarith [hp i,hq i]
  simp only [sum_add_distrib,← mul_sum,sp,sq] at k
  unfold mean at a b
  linarith

theorem massJoint (p : Triple → ℝ) (q : Pair → ℝ) (n m : ℕ) (sp : ∑ i, p i = 1) :
    ∑ i, joint (iid n p) (iid m q) i = (∑ j, q j)^m := by
  simp only [Fintype.sum_prod_type,joint,← mul_sum,← sum_mul,total,sp,one_pow,one_mul]

theorem affinityPower {n m : ℕ} {l τ ρ ε t s a b c d z w : ℝ}
    {G : Sample n m → ℝ} (hg : validOdds l τ ρ ε G) (hu : τ ≤ 1/2)
    (h0 : model l τ ρ t a b z) (h1 : model l τ ρ s c d w)
    (eq : routine t a b z = routine s c d w) (gap : oddsOf t + ε < oddsOf s)
    (r : Pair → ℝ) (hr : ∀ i, r i^2 ≤ audit t i * audit s i) :
    (∑ i, r i)^m ≤ 3/5 := by
  have p := routinePos h0 hu
  have q (i : Pair) : 0 ≤ audit t i := by linarith [auditBase h0.1 (h0.2.1.trans hu) i]
  have v (i : Pair) : 0 ≤ audit s i := by linarith [auditBase h1.1 (h1.2.1.trans hu) i]
  have h := hg _ _ _ _ h1
  rw [← eq] at h
  rw [← massJoint (routine t a b z) r n m (routineTotal _ _ _ _)]
  refine affinityTest _ _ _ G _ _ ε gap ?_ ?_ ?_ ?_ ?_ (hg _ _ _ _ h0) h
  · intro i; exact mul_nonneg (prod_nonneg fun j _ => p _) (prod_nonneg fun j _ => q _)
  · intro i; exact mul_nonneg (prod_nonneg fun j _ => p _) (prod_nonneg fun j _ => v _)
  · intro i
    unfold joint
    rw [mul_pow,mul_mul_mul_comm,← sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold iid
    rw [← prod_pow,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => hr _)
  · rw [massJoint _ _ _ _ (routineTotal _ _ _ _),auditTotal,one_pow]
  · rw [massJoint _ _ _ _ (routineTotal _ _ _ _),auditTotal,one_pow]

theorem blockBound {m : ℕ} (h : (0.999999989444:ℝ)^m ≤ 3/5) : 48000000 < m := by
  by_contra! hm
  have k := pow_le_pow_of_le_one (show (0:ℝ) ≤ 0.999999989444 by norm_num)
    (by norm_num) hm
  have b : (0.992083:ℝ) ≤ (0.999999989444:ℝ)^750000 := by
    have e := one_add_mul_le_pow (show (-2:ℝ) ≤ -0.000000010556 by norm_num) 750000
    rw [show (1:ℝ)+ -0.000000010556 = 0.999999989444 by norm_num] at e
    exact le_trans (by norm_num) e
  have g := pow_le_pow_left₀ (by norm_num) b 64
  rw [← pow_mul] at g
  have v : (0.992083:ℝ)^64 ≤ 3/5 := g.trans (k.trans h)
  norm_num at v

theorem auditBarrier {n m : ℕ} {G : Sample n m → ℝ}
    (hg : validOdds (1/8) (1/4) (1/250) (1/1000) G) : 48000000 < m := by
  let t : ℝ := 0.24971864
  let a : ℝ := (1/32)/t
  have h0 : model (1/8) (1/4) (1/250) t a a (1/64) := by
    apply submodel <;> norm_num [a,t,abs_le]
  have h1 : model (1/8) (1/4) (1/250) (1/4) (1/8) (1/8) (1/64) := by
    apply submodel <;> norm_num [abs_le]
  have eq : routine t a a (1/64) = routine (1/4) (1/8) (1/8) (1/64) := by
    funext i
    unfold routine
    rw [show t*a = 1/4*(1/8) by norm_num [t,a]]
  let r : Pair → ℝ := fun i => if i.1 = i.2 then 0.624929656041/2 else 0.375070333403/2
  have hr : ∀ i, r i^2 ≤ audit t i * audit (1/4) i := by
    rintro ⟨i,j⟩
    cases i <;> cases j <;> norm_num [audit,bit,t,r]
  have b := affinityPower hg (by norm_num) h0 h1 eq (by norm_num [oddsOf,t]) r hr
  rw [show ∑ i, r i = 0.999999989444 by norm_num [r,Fintype.sum_prod_type]] at b
  exact blockBound b
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real

def agreement (τ d : ℝ) :=
  (sqrt ((1+(τ-d))*(1+τ))+sqrt ((1-(τ-d))*(1-τ)))/2

theorem shifted {n m : ℕ} {l τ ρ ε d : ℝ} {G : Sample n m → ℝ}
    (hg : validOdds l τ ρ ε G) (hl : 0 < l) (hl' : l ≤ 1/8) (hu : τ ≤ 1/2)
    (hp : 0 < 2-ε*(1-τ)) (hd : 0 ≤ d) (hs : d ≤ τ/2)
    (gap : tolerance τ ε < d) (ht : 0 < τ)
    (hc : (τ*l)^2 ≤ (l^2+2*ρ)*(τ-d)^2) :
    agreement τ d ^ m ≤ 3/5 := by
  let t := τ-d
  let a := τ*l/t
  let z := (a^2+l^2)/2
  have pt : 0 < t := by unfold t; linarith
  have ut : t ≤ τ := by unfold t; linarith
  have la : l ≤ a := (le_div_iff₀ pt).mpr (by nlinarith)
  have ua : a ≤ 1/4 := (div_le_iff₀ pt).mpr (by unfold t; nlinarith)
  have k : a^2 ≤ l^2+2*ρ := by
    unfold a
    rw [div_pow,div_le_iff₀ (pow_pos pt 2)]
    exact hc
  have zz : 0 ≤ z := by unfold z; positivity
  have uz : z ≤ 1/16 := by unfold z; nlinarith
  have h0 := submodel hl pt.le ut la ua zz uz
    (show |z-a^2| ≤ ρ by unfold z; rw [abs_le]; constructor <;> nlinarith)
  have h1 := submodel hl ht.le (le_refl τ) (le_refl l) (by linarith) zz uz
    (show |z-l^2| ≤ ρ by unfold z; rw [abs_le]; constructor <;> nlinarith)
  have eq : routine t a a z = routine τ l l z := by
    funext i
    unfold routine
    rw [show t*a = τ*l from mul_div_cancel₀ _ pt.ne']
  have g : oddsOf t + ε < oddsOf τ := by
    have := mt (sharpTolerance hd hu hp).mp (not_le.mpr gap)
    unfold t
    linarith
  let r := fun i : Pair => sqrt (audit t i * audit τ i)
  have h := affinityPower hg hu h0 h1 eq g r (fun i => (sq_sqrt (mul_nonneg
    ((by norm_num : (0:ℝ) ≤ 1/16).trans (auditBase pt.le (ut.trans hu) i))
    ((by norm_num : (0:ℝ) ≤ 1/16).trans (auditBase ht.le hu i)))).le)
  have f (x y : ℝ) : sqrt (x/4*(y/4)) = sqrt (x*y)/4 := by
    rw [show x/4*(y/4) = x*y/4^2 by ring,sqrt_div' _ (by norm_num),sqrt_sq (by norm_num)]
  have hsum : ∑ i, r i = agreement τ d := by
    simp [Fintype.sum_prod_type,r,audit,bit,f,agreement,t,sub_eq_add_neg]
    ring
  rwa [hsum] at h

theorem boundaryPower {n m : ℕ} {l τ ρ ε : ℝ} {G : Sample n m → ℝ}
    (hg : validOdds l τ ρ ε G) (hl : 0 < l) (hl' : l ≤ 1/8) (hu : τ ≤ 1/2)
    (hp : 0 < 2-ε*(1-τ)) (he : 0 < ε)
    (hs : tolerance τ ε < τ/2)
    (hc : (τ*l)^2 < (l^2+2*ρ)*(τ-tolerance τ ε)^2) :
    agreement τ (tolerance τ ε) ^ m ≤ 3/5 := by
  let δ := tolerance τ ε
  have pos : 0 < δ := by
    have u : 0 < 1-τ := by linarith
    unfold δ tolerance
    positivity
  have ht : 0 < τ := by change δ < τ/2 at hs; linarith
  by_contra! bad
  have op : IsOpen {d : ℝ | d < τ/2 ∧ (τ*l)^2 < (l^2+2*ρ)*(τ-d)^2 ∧
      3/5 < agreement τ d ^ m} := by
    have u : IsOpen {d : ℝ | d < τ/2} := isOpen_lt continuous_id continuous_const
    have v : IsOpen {d : ℝ | (τ*l)^2 < (l^2+2*ρ)*(τ-d)^2} :=
      isOpen_lt continuous_const (by fun_prop)
    have w : IsOpen {d : ℝ | 3/5 < agreement τ d ^ m} := by
      refine isOpen_lt continuous_const ?_
      unfold agreement
      fun_prop
    exact u.inter (v.inter w)
  obtain ⟨r,pr,mem⟩ := Metric.isOpen_iff.mp op δ ⟨hs,hc,bad⟩
  have h : δ+r/2 ∈ Metric.ball δ r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  obtain ⟨a,b,c⟩ := mem h
  exact (not_le.mpr c) (shifted hg hl hl' hu hp (by linarith : 0 ≤ δ+r/2)
    a.le (show δ < δ+r/2 by linarith) ht b.le)

theorem auditCurve {n m : ℕ} {l τ ρ ε : ℝ} {G : Sample n m → ℝ}
    (hg : validOdds l τ ρ ε G) (hl : 0 < l) (hl' : l ≤ 1/8) (hu : τ ≤ 1/2)
    (hp : 0 < 2-ε*(1-τ)) (he : 0 < ε)
    (hs : tolerance τ ε < τ/2)
    (hc : (τ*l)^2 < (l^2+2*ρ)*(τ-tolerance τ ε)^2) :
    log (3/5) / log (agreement τ (tolerance τ ε)) ≤ (m:ℝ) := by
  have h := boundaryPower hg hl hl' hu hp he hs hc
  have pos : 0 < tolerance τ ε := by
    have u : 0 < 1-τ := by linarith
    unfold tolerance
    positivity
  have pa : 0 < agreement τ (tolerance τ ε) := by
    have p : 0 < 1+(τ-tolerance τ ε) := by linarith
    have q : 0 < 1+τ := by linarith
    exact div_pos (add_pos_of_pos_of_nonneg (sqrt_pos.mpr (mul_pos p q)) (sqrt_nonneg _)) (by norm_num)
  have ua : agreement τ (tolerance τ ε) < 1 := by
    by_contra! e
    linarith [one_le_pow₀ e (n:=m)]
  rw [div_le_iff_of_neg (log_neg pa ua)]
  simpa only [log_pow] using log_le_log (pow_pos pa m) h
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Real Finset
variable {S : Type} [Fintype S]

theorem pairedTail (n : ℕ) (p f : S → ℝ) (μ r : ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hm : mean p f = μ) (hf : ∀ i, f i ^ 2 = 1)
    (hr : 0 < r) (hn : 0 < (n:ℝ))
    (hq : exp (-(n*r^2/2)) ≤ 10/191) :
    mean (iid n p) (miss f μ r) ≤ 1/10 := by
  let q := exp (-(n*r^2/2))
  have pq : 0 < q := exp_pos _
  change q ≤ 10/191 at hq
  have a := betMean n p f μ r hp sp hm hf hr
  have b := betMean n p (fun i => -f i) (-μ) r hp sp
    (by simpa [mean,mul_neg,sum_neg_distrib] using congrArg Neg.neg hm)
    (by simp [hf]) hr
  have k : (1-2*q^2)*mean (iid n p) (miss f μ r) + 2*q^2*(∑ i, iid n p i) ≤
      mean (iid n p) (bet f μ r) + mean (iid n p) (bet (fun i => -f i) (-μ) r) := by
    unfold mean
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm (1-2*q^2),mul_comm (2*q^2),← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hp _)
    unfold miss bet
    rw [sum_neg_distrib]
    let u := r*(∑ i, f (x i)) - n*(r*(μ+r))
    let v := r*(-∑ i, f (x i)) - n*(r*(-μ+r))
    split
    · have prod : exp (u/2)*exp (v/2) = q^2 := by
        unfold q
        rw [← exp_add,← exp_nat_mul]
        congr 1
        unfold u v
        push_cast
        ring
      have sq (y : ℝ) : exp (y/2)^2 = exp y := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have h := sq_nonneg (exp (u/2)-exp (v/2))
      rw [sub_sq, sq u,sq v,mul_assoc,prod] at h
      change _ ≤ exp u + exp v
      linarith
    rename_i he
    rw [abs_le,avg] at he
    rw [mul_one,sub_add_cancel]
    by_cases h : (∑ i, f (x i))/(n:ℝ) - μ ≤ r
    · have l : (∑ i, f (x i))/(n:ℝ) < μ-r := by
        by_contra! e
        exact he ⟨by linarith,h⟩
      have d := (div_lt_iff₀ hn).mp l
      apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [Real.one_le_exp_iff]
      linarith [mul_lt_mul_of_pos_left d hr]
    · have d := (lt_div_iff₀ hn).mp (show μ+r < (∑ i, f (x i))/(n:ℝ) by linarith)
      apply le_add_of_le_of_nonneg _ (exp_pos _).le
      rw [Real.one_le_exp_iff]
      linarith [mul_lt_mul_of_pos_left d hr]
  rw [total,sp,one_pow,mul_one] at k
  have h : 0 < 1-2*q^2 := by nlinarith
  have v : 20*q-18*q^2 ≤ 1 := by nlinarith [sq_nonneg (q-10/191)]
  apply (mul_le_mul_iff_right₀ h).mp
  unfold q at *
  linarith

def auditReport {n m : ℕ} (τ ε : ℝ) (s : Sample n m) :=
  oddsOf (min τ (max 0 (avg W s.2+tolerance τ ε/2)))

theorem dedicatedAudit {n m : ℕ} {l τ ρ ε : ℝ}
    (hu : τ ≤ 1/2) (he : 0 < ε) (hp : 0 < 2-ε*(1-τ))
    (hm : 8*log (191/10)/(tolerance τ ε)^2 ≤ (m:ℝ)) :
    validOdds (n:=n) (m:=m) l τ ρ ε (auditReport τ ε) := by
  intro t a b z h
  have d : 0 < tolerance τ ε := by
    have u : 0 < 1-τ := by linarith
    unfold tolerance
    positivity
  have lv := log_pos (show (1:ℝ) < 191/10 by norm_num)
  have pm : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  let r := tolerance τ ε/2
  have pr : 0 < r := by unfold r; positivity
  have q : exp (-(m*r^2/2)) ≤ 10/191 := by
    have k := (div_le_iff₀ (pow_pos d 2)).mp hm
    have e : -(m*r^2/2) ≤ -log (191/10) := by unfold r; linarith
    refine (exp_le_exp.mpr e).trans ?_
    rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 191/10)]
    norm_num
  have p := routinePos h hu
  have v (i : Pair) : 0 ≤ audit t i := by linarith [auditBase h.1 (h.2.1.trans hu) i]
  have k := pairedTail m (audit t) W t r v (auditTotal _)
    (by simp [mean,audit,W,bit,Fintype.sum_prod_type]; ring)
    (by intro i; simp [W,bit]) pr pm q
  have u := combine (iid n (routine t a b z)) (iid m (audit t)) (fun _ => 0)
    (miss W t r) (by rw [total,routineTotal,one_pow]) (by rw [total,auditTotal,one_pow])
  simp only [zero_add,show mean (iid n (routine t a b z)) (fun _ => 0) = 0 by simp [mean]] at u
  rw [← u] at k
  refine le_trans ?_ k
  unfold mean
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (prod_nonneg fun i _ => p _) (prod_nonneg fun i _ => v _))
  dsimp only [miss]
  split
  · rename_i good
    rw [abs_le] at good
    have lo : t ≤ avg W s.2+r := by linarith
    have hi : min τ (max 0 (avg W s.2+r)) - t ≤ tolerance τ ε := by
      rw [max_eq_right (h.1.trans lo)]
      have k' : min τ (avg W s.2+r) ≤ avg W s.2+r := min_le_right _ _
      unfold r at *
      linarith
    have g := oddsSafe (le_min h.2.1 (lo.trans (le_max_right _ _))) (min_le_left _ _) hu he hp hi
    exact le_of_eq (ite_eq_left g)
  unfold fail
  split <;> norm_num
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact.Confidence
open Finset Real
variable {S : Type} [Fintype S]

def valid {n m : ℕ} (l τ ρ ε α : ℝ) (G : Sample n m → ℝ) :=
  ∀ t a b z, model l τ ρ t a b z →
    mean (joint (iid n (routine t a b z)) (iid m (audit t)))
      (fun s => fail (oddsOf t) (G s) ε) ≤ α

def weight (α : ℝ) := sqrt (α*(1-α))
theorem weighted {α p q r : ℝ} (ha : 0 < α) (hb : α < 1/2)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : r^2 ≤ p*q) :
    2*weight α*r ≤ (1-α)*p+α*q := by
  have v := mul_pos ha (show 0 < 1-α by linarith)
  have e : weight α ^2 = α*(1-α) := sq_sqrt v.le
  have k := mul_le_mul_of_nonneg_left h v.le
  have z : (2*weight α*r)^2 ≤ ((1-α)*p+α*q)^2 := by
    rw [mul_pow,mul_pow,e]
    linarith [sq_nonneg ((1-α)*p-α*q)]
  have u : 0 ≤ (1-α)*p+α*q := add_nonneg (mul_nonneg (by linarith) hp) (mul_nonneg ha.le hq)
  nlinarith

theorem affinityTest {α : ℝ} (ha : 0 < α) (hb : α < 1/2)
    (p q r G : S → ℝ) (x y ε : ℝ) (gap : x+ε < y)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (h : ∀ i, r i^2 ≤ p i*q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (a : mean p (fun i => fail x (G i) ε) ≤ α)
    (b : mean q (fun i => fail y (G i) ε) ≤ α) :
    ∑ i, r i ≤ 2*weight α := by
  have k : ∑ i, 2*weight α*r i ≤ ∑ i, (α*(p i+q i)+(1-2*α)*(p i*fail x (G i) ε + q i*fail y (G i) ε)) := by
    apply sum_le_sum
    intro i _
    have u := weighted ha hb (hp i) (hq i) (h i)
    have v := weighted ha hb (hq i) (hp i) ((h i).trans (mul_comm _ _).le)
    have w := mul_nonneg (show 0 ≤ 1-2*α by linarith) (hp i)
    unfold fail
    split_ifs with e f <;> simp <;> linarith
  simp only [sum_add_distrib,← mul_sum,sp,sq] at k
  unfold mean at a b
  have p0 := mul_pos ha (show 0 < 1-α by linarith)
  have e : weight α ^2 = α*(1-α) := sq_sqrt p0.le
  apply (mul_le_mul_iff_right₀ (show 0 < 2*weight α by unfold weight; positivity)).mp
  linarith [mul_le_mul_of_nonneg_left (add_le_add a b) (show 0 ≤ 1-2*α by linarith)]
theorem affinityPower {n m : ℕ} {l τ ρ ε t s a b c d z w : ℝ}
    {G : Sample n m → ℝ} {α : ℝ} (ha : 0 < α) (hb : α < 1/2) (hg : valid l τ ρ ε α G) (hu : τ ≤ 1/2)
    (h0 : model l τ ρ t a b z) (h1 : model l τ ρ s c d w)
    (eq : routine t a b z = routine s c d w) (gap : oddsOf t + ε < oddsOf s)
    (r : Pair → ℝ) (hr : ∀ i, r i^2 ≤ audit t i * audit s i) :
    (∑ i, r i)^m ≤ 2*weight α := by
  have p := routinePos h0 hu
  have q (i : Pair) : 0 ≤ audit t i := by linarith [auditBase h0.1 (h0.2.1.trans hu) i]
  have v (i : Pair) : 0 ≤ audit s i := by linarith [auditBase h1.1 (h1.2.1.trans hu) i]
  have h := hg _ _ _ _ h1
  rw [← eq] at h
  rw [← massJoint (routine t a b z) r n m (routineTotal _ _ _ _)]
  refine affinityTest ha hb _ _ _ G _ _ ε gap ?_ ?_ ?_ ?_ ?_ (hg _ _ _ _ h0) h
  · intro i; exact mul_nonneg (prod_nonneg fun j _ => p _) (prod_nonneg fun j _ => q _)
  · intro i; exact mul_nonneg (prod_nonneg fun j _ => p _) (prod_nonneg fun j _ => v _)
  · intro i
    unfold joint
    rw [mul_pow,mul_mul_mul_comm,← sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold iid
    rw [← prod_pow,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => hr _)
  · rw [massJoint _ _ _ _ (routineTotal _ _ _ _),auditTotal,one_pow]
  · rw [massJoint _ _ _ _ (routineTotal _ _ _ _),auditTotal,one_pow]



def agreement (τ d : ℝ) :=
  (sqrt ((1+(τ-d))*(1+τ))+sqrt ((1-(τ-d))*(1-τ)))/2

theorem shifted {n m : ℕ} {l τ ρ ε d : ℝ} {G : Sample n m → ℝ}
    {α : ℝ} (ha : 0 < α) (hb : α < 1/2) (hg : valid l τ ρ ε α G) (hl : 0 < l) (hl' : l ≤ 1/8) (hu : τ ≤ 1/2)
    (hp : 0 < 2-ε*(1-τ)) (hd : 0 ≤ d) (hs : d ≤ τ/2)
    (gap : tolerance τ ε < d) (ht : 0 < τ)
    (hc : (τ*l)^2 ≤ (l^2+2*ρ)*(τ-d)^2) :
    agreement τ d ^ m ≤ 2*weight α := by
  let t := τ-d
  let a := τ*l/t
  let z := (a^2+l^2)/2
  have pt : 0 < t := by unfold t; linarith
  have ut : t ≤ τ := by unfold t; linarith
  have la : l ≤ a := (le_div_iff₀ pt).mpr (by nlinarith)
  have ua : a ≤ 1/4 := (div_le_iff₀ pt).mpr (by unfold t; nlinarith)
  have k : a^2 ≤ l^2+2*ρ := by
    unfold a
    rw [div_pow,div_le_iff₀ (pow_pos pt 2)]
    exact hc
  have zz : 0 ≤ z := by unfold z; positivity
  have uz : z ≤ 1/16 := by unfold z; nlinarith
  have h0 := submodel hl pt.le ut la ua zz uz
    (show |z-a^2| ≤ ρ by unfold z; rw [abs_le]; constructor <;> nlinarith)
  have h1 := submodel hl ht.le (le_refl τ) (le_refl l) (by linarith) zz uz
    (show |z-l^2| ≤ ρ by unfold z; rw [abs_le]; constructor <;> nlinarith)
  have eq : routine t a a z = routine τ l l z := by
    funext i
    unfold routine
    rw [show t*a = τ*l from mul_div_cancel₀ _ pt.ne']
  have g : oddsOf t + ε < oddsOf τ := by
    have := mt (sharpTolerance hd hu hp).mp (not_le.mpr gap)
    unfold t
    linarith
  let r := fun i : Pair => sqrt (audit t i * audit τ i)
  have h := affinityPower ha hb hg hu h0 h1 eq g r (fun i => (sq_sqrt (mul_nonneg
    ((by norm_num : (0:ℝ) ≤ 1/16).trans (auditBase pt.le (ut.trans hu) i))
    ((by norm_num : (0:ℝ) ≤ 1/16).trans (auditBase ht.le hu i)))).le)
  have f (x y : ℝ) : sqrt (x/4*(y/4)) = sqrt (x*y)/4 := by
    rw [show x/4*(y/4) = x*y/4^2 by ring,sqrt_div' _ (by norm_num),sqrt_sq (by norm_num)]
  have hsum : ∑ i, r i = agreement τ d := by
    simp [Fintype.sum_prod_type,r,audit,bit,f,agreement,t,sub_eq_add_neg]
    ring
  rwa [hsum] at h

theorem boundaryPower {n m : ℕ} {l τ ρ ε : ℝ} {G : Sample n m → ℝ}
    {α : ℝ} (ha : 0 < α) (hb : α < 1/2) (hg : valid l τ ρ ε α G) (hl : 0 < l) (hl' : l ≤ 1/8) (hu : τ ≤ 1/2)
    (hp : 0 < 2-ε*(1-τ)) (he : 0 < ε)
    (hs : tolerance τ ε < τ/2)
    (hc : (τ*l)^2 < (l^2+2*ρ)*(τ-tolerance τ ε)^2) :
    agreement τ (tolerance τ ε) ^ m ≤ 2*weight α := by
  let δ := tolerance τ ε
  have pos : 0 < δ := by
    have u : 0 < 1-τ := by linarith
    unfold δ tolerance
    positivity
  have ht : 0 < τ := by change δ < τ/2 at hs; linarith
  by_contra! bad
  have op : IsOpen {d : ℝ | d < τ/2 ∧ (τ*l)^2 < (l^2+2*ρ)*(τ-d)^2 ∧
      2*weight α < agreement τ d ^ m} := by
    have u : IsOpen {d : ℝ | d < τ/2} := isOpen_lt continuous_id continuous_const
    have v : IsOpen {d : ℝ | (τ*l)^2 < (l^2+2*ρ)*(τ-d)^2} :=
      isOpen_lt continuous_const (by fun_prop)
    have w : IsOpen {d : ℝ | 2*weight α < agreement τ d ^ m} := by
      refine isOpen_lt continuous_const ?_
      unfold agreement
      fun_prop
    exact u.inter (v.inter w)
  obtain ⟨r,pr,mem⟩ := Metric.isOpen_iff.mp op δ ⟨hs,hc,bad⟩
  have h : δ+r/2 ∈ Metric.ball δ r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  obtain ⟨a,b,c⟩ := mem h
  exact (not_le.mpr c) (shifted ha hb hg hl hl' hu hp (by linarith : 0 ≤ δ+r/2)
    a.le (show δ < δ+r/2 by linarith) ht b.le)

theorem auditCurve {n m : ℕ} {l τ ρ ε : ℝ} {G : Sample n m → ℝ}
    {α : ℝ} (ha : 0 < α) (hb : α < 1/2) (hg : valid l τ ρ ε α G) (hl : 0 < l) (hl' : l ≤ 1/8) (hu : τ ≤ 1/2)
    (hp : 0 < 2-ε*(1-τ)) (he : 0 < ε)
    (hs : tolerance τ ε < τ/2)
    (hc : (τ*l)^2 < (l^2+2*ρ)*(τ-tolerance τ ε)^2) :
    log (2*weight α) / log (agreement τ (tolerance τ ε)) ≤ (m:ℝ) := by
  have h := boundaryPower ha hb hg hl hl' hu hp he hs hc
  have pos : 0 < tolerance τ ε := by
    have u : 0 < 1-τ := by linarith
    unfold tolerance
    positivity
  have pa : 0 < agreement τ (tolerance τ ε) := by
    have p : 0 < 1+(τ-tolerance τ ε) := by linarith
    have q : 0 < 1+τ := by linarith
    exact div_pos (add_pos_of_pos_of_nonneg (sqrt_pos.mpr (mul_pos p q)) (sqrt_nonneg _)) (by norm_num)
  have ua : agreement τ (tolerance τ ε) < 1 := by
    by_contra! e
    have sq : weight α ^2 = α*(1-α) := sq_sqrt (mul_nonneg ha.le (by linarith))
    have k : 1 ≤ 2*weight α := (one_le_pow₀ e (n:=m)).trans h
    nlinarith [sq_pos_of_pos (show 0 < 1/2-α by linarith)]
  rw [div_le_iff_of_neg (log_neg pa ua)]
  simpa only [log_pow] using log_le_log (pow_pos pa m) h


def factor (α : ℝ) := (1+sqrt (1-2*α*(1-α)))/α

theorem factorSpec {α : ℝ} (ha : 0 < α) (hb : α < 1/2) :
    2 < factor α ∧ 2*(factor α)⁻¹-2*((factor α)⁻¹)^2 =
      α*(1-2*((factor α)⁻¹)^2) := by
  have e : 0 ≤ 1-2*α*(1-α) := by nlinarith [sq_nonneg (α-1/2)]
  have b : 2 < factor α := (lt_div_iff₀ ha).mpr (by linarith [sqrt_nonneg (1-2*α*(1-α))])
  have p : 0 < factor α := by linarith
  have k : α*factor α = 1+sqrt (1-2*α*(1-α)) := mul_div_cancel₀ _ ha.ne'
  have h : (α*factor α-1)^2 = 1-2*α*(1-α) := by rw [k,add_sub_cancel_left,sq_sqrt e]
  refine ⟨b,?_⟩
  field_simp
  apply (mul_right_inj' ha.ne').mp
  linarith

theorem quadratic {α q : ℝ} (ha : 0 < α) (hb : α < 1/2)
    (pq : 0 < q) (hq : q ≤ (factor α)⁻¹) :
    0 < 1-2*q^2 ∧ 2*q-2*q^2 ≤ α*(1-2*q^2) := by
  obtain ⟨b,e⟩ := factorSpec ha hb
  have f : (factor α)⁻¹ < 1/2 := by
    rw [inv_eq_one_div,div_lt_iff₀ (by linarith : 0 < factor α)]
    linarith
  have u : 0 ≤ 1-(1-α)*(q+(factor α)⁻¹) := by nlinarith
  exact ⟨by nlinarith,by linarith [mul_nonneg (sub_nonneg.mpr hq) u]⟩
theorem pairedTail {α : ℝ} (ha : 0 < α) (hb : α < 1/2) (n : ℕ) (p f : S → ℝ) (μ r : ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hm : mean p f = μ) (hf : ∀ i, f i ^ 2 = 1)
    (hr : 0 < r) (hn : 0 < (n:ℝ))
    (hq : exp (-(n*r^2/2)) ≤ (factor α)⁻¹) :
    mean (iid n p) (miss f μ r) ≤ α := by
  let q := exp (-(n*r^2/2))
  have pq : 0 < q := exp_pos _
  change q ≤ (factor α)⁻¹ at hq
  have a := betMean n p f μ r hp sp hm hf hr
  have b := betMean n p (fun i => -f i) (-μ) r hp sp
    (by simpa [mean,mul_neg,sum_neg_distrib] using congrArg Neg.neg hm)
    (by simp [hf]) hr
  have k : (1-2*q^2)*mean (iid n p) (miss f μ r) + 2*q^2*(∑ i, iid n p i) ≤
      mean (iid n p) (bet f μ r) + mean (iid n p) (bet (fun i => -f i) (-μ) r) := by
    unfold mean
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm (1-2*q^2),mul_comm (2*q^2),← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hp _)
    unfold miss bet
    rw [sum_neg_distrib]
    let u := r*(∑ i, f (x i)) - n*(r*(μ+r))
    let v := r*(-∑ i, f (x i)) - n*(r*(-μ+r))
    split
    · have prod : exp (u/2)*exp (v/2) = q^2 := by
        unfold q
        rw [← exp_add,← exp_nat_mul]
        congr 1
        unfold u v
        push_cast
        ring
      have sq (y : ℝ) : exp (y/2)^2 = exp y := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have h := sq_nonneg (exp (u/2)-exp (v/2))
      rw [sub_sq, sq u,sq v,mul_assoc,prod] at h
      change _ ≤ exp u + exp v
      linarith
    rename_i he
    rw [abs_le,avg] at he
    rw [mul_one,sub_add_cancel]
    by_cases h : (∑ i, f (x i))/(n:ℝ) - μ ≤ r
    · have l : (∑ i, f (x i))/(n:ℝ) < μ-r := by
        by_contra! e
        exact he ⟨by linarith,h⟩
      have d := (div_lt_iff₀ hn).mp l
      apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [Real.one_le_exp_iff]
      linarith [mul_lt_mul_of_pos_left d hr]
    · have d := (lt_div_iff₀ hn).mp (show μ+r < (∑ i, f (x i))/(n:ℝ) by linarith)
      apply le_add_of_le_of_nonneg _ (exp_pos _).le
      rw [Real.one_le_exp_iff]
      linarith [mul_lt_mul_of_pos_left d hr]
  rw [total,sp,one_pow,mul_one] at k
  obtain ⟨h,v⟩ := quadratic ha hb pq hq
  apply (mul_le_mul_iff_right₀ h).mp
  unfold q at *
  linarith

def auditReport {n m : ℕ} (τ ε : ℝ) (s : Sample n m) :=
  oddsOf (min τ (max 0 (avg W s.2+tolerance τ ε/2)))

theorem dedicatedAudit {α : ℝ} (ha : 0 < α) (hb : α < 1/2) {n m : ℕ} {l τ ρ ε : ℝ}
    (hu : τ ≤ 1/2) (he : 0 < ε) (hp : 0 < 2-ε*(1-τ))
    (hm : 8*log (factor α)/(tolerance τ ε)^2 ≤ (m:ℝ)) :
    valid (n:=n) (m:=m) l τ ρ ε α (auditReport τ ε) := by
  intro t a b z h
  have d : 0 < tolerance τ ε := by
    have u : 0 < 1-τ := by linarith
    unfold tolerance
    positivity
  have lv := log_pos (show (1:ℝ) < factor α by linarith [(factorSpec ha hb).1])
  have pm : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  let r := tolerance τ ε/2
  have pr : 0 < r := by unfold r; positivity
  have q : exp (-(m*r^2/2)) ≤ (factor α)⁻¹ := by
    have k := (div_le_iff₀ (pow_pos d 2)).mp hm
    have e : -(m*r^2/2) ≤ -log (factor α) := by unfold r; linarith
    refine (exp_le_exp.mpr e).trans ?_
    rw [exp_neg,exp_log (by linarith [(factorSpec ha hb).1] : (0:ℝ) < factor α)]
  have p := routinePos h hu
  have v (i : Pair) : 0 ≤ audit t i := by linarith [auditBase h.1 (h.2.1.trans hu) i]
  have k := pairedTail ha hb m (audit t) W t r v (auditTotal _)
    (by simp [mean,audit,W,bit,Fintype.sum_prod_type]; ring)
    (by intro i; simp [W,bit]) pr pm q
  have u := combine (iid n (routine t a b z)) (iid m (audit t)) (fun _ => 0)
    (miss W t r) (by rw [total,routineTotal,one_pow]) (by rw [total,auditTotal,one_pow])
  simp only [zero_add,show mean (iid n (routine t a b z)) (fun _ => 0) = 0 by simp [mean]] at u
  rw [← u] at k
  refine le_trans ?_ k
  unfold mean
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (prod_nonneg fun i _ => p _) (prod_nonneg fun i _ => v _))
  dsimp only [miss]
  split
  · rename_i good
    rw [abs_le] at good
    have lo : t ≤ avg W s.2+r := by linarith
    have hi : min τ (max 0 (avg W s.2+r)) - t ≤ tolerance τ ε := by
      rw [max_eq_right (h.1.trans lo)]
      have k' : min τ (avg W s.2+r) ≤ avg W s.2+r := min_le_right _ _
      unfold r at *
      linarith
    have g := oddsSafe (le_min h.2.1 (lo.trans (le_max_right _ _))) (min_le_left _ _) hu he hp hi
    exact le_of_eq (ite_eq_left g)
  unfold fail
  split <;> norm_num
end Boundless.Curated.CS_H_CI_0051.Exact.Confidence
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real
variable {S : Type} [Fintype S]

theorem edge {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : r^2 ≤ p*q) :
    28*r ≤ 49*p+4*q := by
  by_contra! e
  nlinarith [sq_nonneg (49*p-4*q),mul_pos (sub_pos.mpr e)
    (show 0 < 28*r+(49*p+4*q) by linarith)]

theorem threeLaw (p q s r v G : S → ℝ) (x y z ε : ℝ)
    (xy : x+ε < y) (yz : y+ε < z) (he : 0 ≤ ε)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 ≤ s i)
    (hr : ∀ i, r i^2 ≤ p i*q i) (hv : ∀ i, v i^2 ≤ q i*s i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (ss : ∑ i, s i = 1)
    (a : mean p (fun i => fail x (G i) ε) ≤ 1/10)
    (b : mean q (fun i => fail y (G i) ε) ≤ 1/10)
    (c : mean s (fun i => fail z (G i) ε) ≤ 1/10) :
    min (∑ i, r i) (∑ i, v i) ≤ 59/112 := by
  have k : ∑ i, 28*(r i+v i) ≤ ∑ i, (4*(p i+2*q i+s i)+45*(p i*fail x (G i) ε +
      q i*fail y (G i) ε + s i*fail z (G i) ε)) := by
    apply sum_le_sum
    intro i _
    have h1 := edge (hp i) (hq i) (hr i)
    have h2 := edge (hq i) (hp i) ((hr i).trans (mul_comm _ _).le)
    have h3 := edge (hq i) (hs i) (hv i)
    have h4 := edge (hs i) (hq i) ((hv i).trans (mul_comm _ _).le)
    unfold fail
    split_ifs with e f g <;> simp <;> linarith [hp i,hq i,hs i]
  simp only [sum_add_distrib,← mul_sum,sp,sq,ss] at k
  unfold mean at a b c
  by_contra! w
  linarith [(lt_min_iff.mp w).1,(lt_min_iff.mp w).2]

theorem liftEdge {n m : ℕ} (p : Triple → ℝ) (t u : ℝ) (r : Pair → ℝ)
    (h : ∀ i, r i^2 ≤ audit t i*audit u i) (x : Sample n m) :
    joint (iid n p) (iid m r) x ^ 2 ≤
    joint (iid n p) (iid m (audit t)) x * joint (iid n p) (iid m (audit u)) x := by
  unfold joint
  rw [mul_pow,mul_mul_mul_comm,← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold iid
  rw [← prod_pow,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => h _)

theorem powerStep {x a b : ℝ} {k : ℕ} (px : 0 ≤ x) (pa : 0 ≤ a)
    (h : a ≤ x^k) (i : ℕ) (hb : b ≤ a^2*x^i) : b ≤ x^(k*2+i) := by
  rw [pow_add,pow_mul]
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pa h 2) (pow_nonneg px _))

set_option maxHeartbeats 2000000 in
theorem firstBlock (x : ℝ) (hx : 0.999999989427652285 = x) : 0.9999217676868023469 ≤ x^7400 := by
  have px : 0 ≤ x := by rw [← hx]; norm_num
  have h0 : 1 ≤ x^0 := by simp
  have h1 : 0.9999999894276522850 ≤ x^1 := powerStep px (by norm_num) h0 1 (by rw [← hx]; norm_num)
  have h2 : 0.9999999682829571903 ≤ x^3 := powerStep px (by norm_num) h1 1 (by rw [← hx]; norm_num)
  have h3 : 0.9999999259935683422 ≤ x^7 := powerStep px (by norm_num) h2 1 (by rw [← hx]; norm_num)
  have h4 : 0.9999998519871421613 ≤ x^14 := powerStep px (by norm_num) h3 0 (by rw [← hx]; norm_num)
  have h5 : 0.9999997039743062304 ≤ x^28 := powerStep px (by norm_num) h4 0 (by rw [← hx]; norm_num)
  have h6 : 0.9999993973763586363 ≤ x^57 := powerStep px (by norm_num) h5 1 (by rw [← hx]; norm_num)
  have h7 : 0.9999987841807454551 ≤ x^115 := powerStep px (by norm_num) h6 1 (by rw [← hx]; norm_num)
  have h8 : 0.9999975577906471197 ≤ x^231 := powerStep px (by norm_num) h7 1 (by rw [← hx]; norm_num)
  have h9 : 0.9999951155872586259 ≤ x^462 := powerStep px (by norm_num) h8 0 (by rw [← hx]; norm_num)
  have h10 : 0.9999902206261303037 ≤ x^925 := powerStep px (by norm_num) h9 1 (by rw [← hx]; norm_num)
  have h11 : 0.9999804413478967606 ≤ x^1850 := powerStep px (by norm_num) h10 0 (by rw [← hx]; norm_num)
  have h12 : 0.9999608830783343932 ≤ x^3700 := powerStep px (by norm_num) h11 0 (by rw [← hx]; norm_num)
  have h13 : 0.9999217676868023469 ≤ x^7400 := powerStep px (by norm_num) h12 0 (by rw [← hx]; norm_num)
  exact h13

set_option maxHeartbeats 2000000 in
theorem finalBlock : (0.5267857189995082688:ℝ) ≤ (0.999999989427652285:ℝ)^60626214 := by
  generalize hx : (0.999999989427652285:ℝ) = x
  have px : 0 ≤ x := by rw [← hx]; norm_num
  have h13 := firstBlock x hx
  have h14 : 0.9998435309232059407 ≤ x^14801 := powerStep px (by norm_num) h13 1 (by rw [← hx]; norm_num)
  have h15 : 0.9996870863289838741 ≤ x^29602 := powerStep px (by norm_num) h14 0 (by rw [← hx]; norm_num)
  have h16 : 0.9993742600072009710 ≤ x^59205 := powerStep px (by norm_num) h15 1 (by rw [← hx]; norm_num)
  have h17 : 0.9987489115649405301 ≤ x^118410 := powerStep px (by norm_num) h16 0 (by rw [← hx]; norm_num)
  have h18 : 0.9974993778062430205 ≤ x^236821 := powerStep px (by norm_num) h17 1 (by rw [← hx]; norm_num)
  have h19 : 0.9950050087238419509 ≤ x^473642 := powerStep px (by norm_num) h18 0 (by rw [← hx]; norm_num)
  have h20 : 0.9900349673855327968 ≤ x^947284 := powerStep px (by norm_num) h19 0 (by rw [← hx]; norm_num)
  have h21 : 0.9801692262833829992 ≤ x^1894569 := powerStep px (by norm_num) h20 1 (by rw [← hx]; norm_num)
  have h22 : 0.9607317121529656660 ≤ x^3789138 := powerStep px (by norm_num) h21 0 (by rw [← hx]; norm_num)
  have h23 : 0.9230054227363688763 ≤ x^7578276 := powerStep px (by norm_num) h22 0 (by rw [← hx]; norm_num)
  have h24 : 0.8519390013937475654 ≤ x^15156553 := powerStep px (by norm_num) h23 1 (by rw [← hx]; norm_num)
  have h25 : 0.7258000544223651881 ≤ x^30313107 := powerStep px (by norm_num) h24 1 (by rw [← hx]; norm_num)
  have h26 : 0.5267857189995082688 ≤ x^60626214 := powerStep px (by norm_num) h25 0 (by rw [← hx]; norm_num)
  exact h26

set_option maxHeartbeats 1500000 in
theorem certifiedThree {n m : ℕ} {G : Sample n m → ℝ}
    (hg : validOdds (1/8) (1/4) (1/250) (1/1000) G) : 60626215 ≤ m := by
  let p := routine (1/4) (1/8) (1/8) (1/64)
  have sp : ∑ i, p i = 1 := routineTotal _ _ _ _
  have pp : ∀ i, 0 ≤ p i := by
    rintro ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> norm_num [p,routine,bit]
  let t0 : ℝ := 0.2494368
  let a0 : ℝ := (1/32)/t0
  have M0 : model (1/8) (1/4) (1/250) t0 a0 a0 (1/64) := by
    apply submodel <;> norm_num [a0,t0,abs_le]
  have H0 := hg _ _ _ _ M0
  have E0 : routine t0 a0 a0 (1/64) = p := by
    funext o
    unfold p routine
    rw [show t0*a0 = 1/4*(1/8) by norm_num [a0,t0]]
  rw [E0] at H0
  have Q0 (o : Pair) : 0 ≤ audit t0 o :=
    le_trans (by norm_num) (auditBase M0.1 (M0.2.1.trans (by norm_num)) o)
  let t1 : ℝ := 0.2497184
  let a1 : ℝ := (1/32)/t1
  have M1 : model (1/8) (1/4) (1/250) t1 a1 a1 (1/64) := by
    apply submodel <;> norm_num [a1,t1,abs_le]
  have H1 := hg _ _ _ _ M1
  have E1 : routine t1 a1 a1 (1/64) = p := by
    funext o
    unfold p routine
    rw [show t1*a1 = 1/4*(1/8) by norm_num [a1,t1]]
  rw [E1] at H1
  have Q1 (o : Pair) : 0 ≤ audit t1 o :=
    le_trans (by norm_num) (auditBase M1.1 (M1.2.1.trans (by norm_num)) o)
  let t2 : ℝ := 0.25
  let a2 : ℝ := (1/32)/t2
  have M2 : model (1/8) (1/4) (1/250) t2 a2 a2 (1/64) := by
    apply submodel <;> norm_num [a2,t2,abs_le]
  have H2 := hg _ _ _ _ M2
  have E2 : routine t2 a2 a2 (1/64) = p := by
    funext o
    unfold p routine
    rw [show t2*a2 = 1/4*(1/8) by norm_num [a2,t2]]
  rw [E2] at H2
  have Q2 (o : Pair) : 0 ≤ audit t2 o :=
    le_trans (by norm_num) (auditBase M2.1 (M2.2.1.trans (by norm_num)) o)
  let r0 : Pair → ℝ := fun o => if o.1 = o.2 then 0.6247887960337317060/2 else 0.3752111933955062593/2
  have R0 : ∀ o, r0 o^2 ≤ audit t0 o*audit t1 o := by
    rintro ⟨j,k⟩
    cases j <;> cases k <;> norm_num [audit,bit,t0,t1,r0]
  have L0 : (0.999999989427652285:ℝ) ≤ ∑ o, r0 o := by norm_num [r0,Fintype.sum_prod_type]
  let r1 : Pair → ℝ := fun o => if o.1 = o.2 then 0.6249295960346253276/2 else 0.3750703933930269575/2
  have R1 : ∀ o, r1 o^2 ≤ audit t1 o*audit t2 o := by
    rintro ⟨j,k⟩
    cases j <;> cases k <;> norm_num [audit,bit,t1,t2,r1]
  have L1 : (0.999999989427652285:ℝ) ≤ ∑ o, r1 o := by norm_num [r1,Fintype.sum_prod_type]
  have h := threeLaw (joint (iid n p) (iid m (audit t0))) (joint (iid n p) (iid m (audit t1))) (joint (iid n p) (iid m (audit t2))) (joint (iid n p) (iid m r0)) (joint (iid n p) (iid m r1)) G _ _ _ _
    (by norm_num [oddsOf,t0,t1]) (by norm_num [oddsOf,t1,t2]) (by norm_num)
    (fun _ => mul_nonneg (prod_nonneg fun _ _ => pp _) (prod_nonneg fun _ _ => Q0 _))
    (fun _ => mul_nonneg (prod_nonneg fun _ _ => pp _) (prod_nonneg fun _ _ => Q1 _))
    (fun _ => mul_nonneg (prod_nonneg fun _ _ => pp _) (prod_nonneg fun _ _ => Q2 _))
    (liftEdge p _ _ _ R0) (liftEdge p _ _ _ R1)
    (by rw [massJoint _ _ _ _ sp,auditTotal,one_pow])
    (by rw [massJoint _ _ _ _ sp,auditTotal,one_pow])
    (by rw [massJoint _ _ _ _ sp,auditTotal,one_pow]) H0 H1 H2
  rw [massJoint _ _ _ _ sp,massJoint _ _ _ _ sp] at h
  by_contra! hm
  have k := pow_le_pow_of_le_one (show (0:ℝ) ≤ 0.999999989427652285 by norm_num)
    (by norm_num) (show m ≤ 60626214 by omega)
  have pos : (0:ℝ) ≤ 0.999999989427652285 := by norm_num
  have w := (le_min (pow_le_pow_left₀ pos L0 m) (pow_le_pow_left₀ pos L1 m)).trans h
  have contra (x y : ℝ) (h : 0.5267857189995082688 ≤ x) (k : x ≤ y) (v : y ≤ 59/112) : False := by linarith
  exact contra _ _ finalBlock k w
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real
variable {S : Type} [Fintype S]

def below (p G : S → ℝ) (x : ℝ) :=
  ∑ i, if G i < x then p i else 0
def above (p G : S → ℝ) (x : ℝ) :=
  ∑ i, if x < G i then p i else 0

theorem chainEdge {c p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : r^2 ≤ p*q) :
    2*c*r ≤ c^2*p+q := by
  have k := mul_le_mul_of_nonneg_left h (sq_nonneg c)
  have z : (2*c*r)^2 ≤ (c^2*p+q)^2 := by
    rw [mul_pow,mul_pow]
    linarith [sq_nonneg (c^2*p-q)]
  have a : 0 ≤ c^2*p+q := by positivity
  nlinarith

theorem chainTest (k : ℕ) (p r : ℕ → S → ℝ) (G : S → ℝ) (x : ℕ → ℝ)
    (ε α c : ℝ) (he : 0 ≤ ε) (hc : 1 ≤ c)
    (hp : ∀ j ≤ k, ∀ i, 0 ≤ p j i) (sp : ∀ j ≤ k, ∑ i, p j i = 1)
    (gap : ∀ j < k, x j + ε < x (j+1))
    (hr : ∀ j < k, ∀ i, r j i ^ 2 ≤ p j i * p (j+1) i)
    (ok : ∀ j ≤ k, mean (p j) (fun i => fail (x j) (G i) ε) ≤ α) :
    2*c*(∑ j ∈ range k, ∑ i, r j i) ≤ 2*k+(c^2-1)*((k:ℝ)+1)*α := by
  let L := fun j => below (p j) G (x j)
  let U := fun j => above (p j) G (x j+ε)
  have side (j : ℕ) (hj : j ≤ k) : L j + U j ≤ α := by
    refine le_trans ?_ (ok j hj)
    unfold L U below above mean
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    dsimp only [fail]
    split_ifs <;> simp <;> linarith [hp j hj i]
  have d : 0 ≤ c^2-1 := by nlinarith
  have edge (j : ℕ) (hj : j < k) :
      2*c*(∑ i, r j i) ≤ 2+(c^2-1)*(U j+L (j+1)) := by
    have w : ∑ i, 2*c*r j i ≤ ∑ i, (p j i+p (j+1) i+(c^2-1)*
        ((if x j+ε < G i then p j i else 0)+(if G i < x (j+1) then p (j+1) i else 0))) := by
      apply sum_le_sum
      intro i _
      have a := hp j hj.le i
      have b := hp (j+1) hj i
      have f := chainEdge (c:=c) a b (hr j hj i)
      have g := chainEdge (c:=c) b a ((hr j hj i).trans (mul_comm _ _).le)
      split_ifs <;> simp <;> linarith [gap j hj,mul_nonneg d b]
    simp only [sum_add_distrib,← mul_sum,sp j hj.le,sp (j+1) hj] at w
    unfold U L above below
    linarith
  have aux (j : ℕ) (hj : j ≤ k) :
      2*c*(∑ i ∈ range j, ∑ a, r i a) + (c^2-1)*U j ≤ 2*j+(c^2-1)*((j:ℝ)+1)*α := by
    induction j with
    | zero =>
      have h : 0 ≤ L 0 := sum_nonneg fun i _ => by split; exact hp 0 hj i; exact le_rfl
      simp only [range_zero,sum_empty,Nat.cast_zero]
      linarith [mul_le_mul_of_nonneg_left (side 0 hj) d,mul_nonneg d h]
    | succ j ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith [ih (by omega),edge j hj,mul_le_mul_of_nonneg_left (side (j+1) hj) d]
  have h : 0 ≤ U k := sum_nonneg fun i _ => by split; exact hp k le_rfl i; exact le_rfl
  linarith [aux k le_rfl,mul_nonneg d h]

theorem overlapChain (k : ℕ) (p : ℕ → S → ℝ) (G : S → ℝ) (x : ℕ → ℝ)
    (ε α : ℝ) (he : 0 ≤ ε) (hp : ∀ j ≤ k, ∀ i, 0 ≤ p j i)
    (gap : ∀ j < k, x j + ε < x (j+1))
    (ok : ∀ j ≤ k, mean (p j) (fun i => fail (x j) (G i) ε) ≤ α) :
    ∑ j ∈ range k, ∑ i, min (p j i) (p (j+1) i) ≤ ((k:ℝ)+1)*α := by
  let L := fun j => below (p j) G (x j)
  let U := fun j => above (p j) G (x j+ε)
  have side (j : ℕ) (hj : j ≤ k) : L j + U j ≤ α := by
    refine le_trans ?_ (ok j hj)
    unfold L U below above mean
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    dsimp only [fail]
    split_ifs <;> simp <;> linarith [hp j hj i]
  let B := fun j => ∑ i, min (p j i) (p (j+1) i)
  have edge (j : ℕ) (hj : j < k) : B j ≤ U j + L (j+1) := by
    unfold B U L above below
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs <;> linarith [gap j hj, hp j hj.le i, hp (j+1) hj i,
      min_le_left (p j i) (p (j+1) i), min_le_right (p j i) (p (j+1) i)]
  have aux (j : ℕ) (hj : j ≤ k) :
      (∑ i ∈ range j, B i) + U j ≤ ((j:ℝ)+1)*α := by
    induction j with
    | zero =>
      have h : 0 ≤ L 0 := sum_nonneg fun i _ => by split; exact hp 0 hj i; exact le_rfl
      simp only [range_zero,sum_empty,Nat.cast_zero]
      linarith [side 0 hj]
    | succ j ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith [ih (by omega),edge j hj,side (j+1) hj]
  have h : 0 ≤ U k := sum_nonneg fun i _ => by split; exact hp k le_rfl i; exact le_rfl
  exact (le_add_of_nonneg_right h).trans (aux k le_rfl)
end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real

theorem ratioBound {l ρ t s a b c d : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ ρ)
    (ht : 0 ≤ t) (hs : t ≤ s) (hc : l ≤ c) (hd : l ≤ d)
    (ha : a ≤ 1/2) (hx : s*c ≤ t*a) (hy : s*d ≤ t*b)
    (hz : a*b-c*d ≤ 2*ρ) :
    s*l ≤ t * min (1/2) (√(l^2+2*ρ)) := by
  have h := ht.trans hs
  rw [mul_min_of_nonneg _ _ ht]
  refine le_min ((mul_le_mul_of_nonneg_left hc h).trans (hx.trans
    (mul_le_mul_of_nonneg_left ha ht))) ?_
  have p : s^2*(c*d) ≤ t^2*(a*b) := by
    convert mul_le_mul hx hy (mul_nonneg h (hl.trans hd))
      ((mul_nonneg h (hl.trans hc)).trans hx) using 1 <;> ring
  have q := mul_le_mul_of_nonneg_left hz (sq_nonneg t)
  have u : l^2 ≤ c*d := by rw [sq]; exact mul_le_mul hc hd hl (hl.trans hc)
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ s^2-t^2 by nlinarith)
  have w := congrArg (fun x : ℝ => t^2*x) (Real.sq_sqrt (show 0 ≤ l^2+2*ρ by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [p,q,v,w]

theorem ratioAttained {l ρ τ A : ℝ} (hl : 0 < l) (hr : 0 ≤ ρ)
    (hA : A = min (1/2) (√(l^2+2*ρ))) (hu : l ≤ 1/2) :
    let z := (A^2+l^2)/2
    l ≤ A ∧ A ≤ 1/2 ∧ (τ*l/A)*A = τ*l ∧
      ∀ x ∈ ({A,l} : Set ℝ), |z-x*x| ≤ ρ ∧
        ∀ i j, 0 ≤ (1+bit i*x+bit j*x+bit i*bit j*z)/4 := by
  have hw := Real.sq_sqrt (show 0 ≤ l^2+2*ρ by positivity)
  have low : l ≤ A := by
    rw [hA]
    exact le_min hu (le_of_sq_le_sq (by linarith) (by positivity))
  have top : A ≤ 1/2 := hA ▸ min_le_left _ _
  have cap : A ≤ √(l^2+2*ρ) := hA ▸ min_le_right _ _
  have pos := hl.trans_le low
  have h2 : A^2 ≤ l^2+2*ρ := by nlinarith
  refine ⟨low, top, div_mul_cancel₀ _ pos.ne', ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> constructor
  all_goals first | (apply abs_le.mpr; constructor <;> nlinarith) |
    (apply cellBack (by positivity) (by positivity) <;> (try simp only [sub_self, abs_zero]) <;> nlinarith)

end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real

theorem modulusWitness {l τ ρ η A : ℝ} (hl : 0 < l) (ht : 0 ≤ τ)
    (hr : 0 ≤ ρ) (he : 0 ≤ η) (hu : η ≤ τ*l)
    (ha : l ≤ A) (hb : A ≤ 1/2) (hc : A^2 ≤ l^2+2*ρ+η) :
    let t := (τ*l-η)/A
    0 ≤ t ∧ t ≤ τ ∧ τ*l-t*A = η ∧
    ∃ z w : ℝ, |z-A*A| ≤ ρ ∧ |w-l*l| ≤ ρ ∧ |z-w| ≤ η ∧
      0 ≤ w ∧ w ≤ 1/4 ∧
      (∀ i j, 0 ≤ (1+bit i*A+bit j*A+bit i*bit j*z)/4) ∧
      (∀ i j, 0 ≤ (1+bit i*l+bit j*l+bit i*bit j*w)/4) := by
  have hp := hl.trans_le ha
  have hd : l^2 ≤ A^2 := by nlinarith
  have hh : A^2 ≤ 1/4 := by nlinarith
  let q := min ρ ((A^2-l^2)/2)
  have hq : 0 ≤ q := le_min hr (by linarith)
  have h1 : q ≤ ρ := min_le_left _ _
  have h2 : q ≤ (A^2-l^2)/2 := min_le_right _ _
  have h3 : (A^2-l^2-η)/2 ≤ q := le_min (by linarith) (by linarith)
  refine ⟨div_nonneg (sub_nonneg.mpr hu) hp.le,
    (div_le_iff₀ hp).mpr (by nlinarith), ?_, A^2-q, l^2+q,
    ?_, ?_, ?_, by positivity, by linarith, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hp.ne']; ring
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> linarith
  · apply cellBack hp.le hp.le
    · nlinarith
    · rw [sub_self, abs_zero]; linarith
  · apply cellBack hl.le hl.le
    · nlinarith
    · rw [sub_self, abs_zero]; linarith

theorem momentEnergy (x y z : ℝ) :
    (x+y+z)^2+(x-y-z)^2+(-x+y-z)^2+(-x-y+z)^2 =
      4*(x^2+y^2+z^2) := by ring

end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real
theorem jointWitness {l τ ρ η A t : ℝ} (hl : 0 < l) (ht : 0 ≤ τ)
    (hr : 0 ≤ ρ) (he : 0 ≤ η) (hu : η ≤ τ*l)
    (ha : l ≤ A) (hb : A ≤ 1/2) (hc : A^2 ≤ l^2+2*ρ+η)
    (hlo : (τ*l-η)/A ≤ t) (hhi : t ≤ τ) :
    ∃ B z w : ℝ, l ≤ B ∧ B ≤ 1/2 ∧ |τ*l-t*B| ≤ η ∧
      |z-B*B| ≤ ρ ∧ |w-l*l| ≤ ρ ∧ |z-w| ≤ η ∧
      0 ≤ w ∧ w ≤ 1/4 ∧
      (∀ i j, 0 ≤ (1+bit i*B+bit j*B+bit i*bit j*z)/4) ∧
      (∀ i j, 0 ≤ (1+bit i*l+bit j*l+bit i*bit j*w)/4) := by
  have hp := hl.trans_le ha
  have mid : ∃ B : ℝ, l ≤ B ∧ B ≤ A ∧ |τ*l-t*B| ≤ η := by
    by_cases h : t*A ≤ τ*l
    · exact ⟨A, ha, le_rfl, abs_le.mpr ⟨by linarith, by linarith [(div_le_iff₀ hp).mp hlo]⟩⟩
    · have pt : 0 < t := pos_of_mul_pos_left (lt_of_le_of_lt (mul_nonneg ht hl.le)
        (lt_of_not_ge h)) hp.le
      refine ⟨τ*l/t, (le_div_iff₀ pt).mpr (by nlinarith),
        (div_le_iff₀ pt).mpr (by nlinarith), ?_⟩
      rw [mul_div_cancel₀ _ pt.ne', sub_self, abs_zero]
      exact he
  obtain ⟨B,bl,ba,gap⟩ := mid
  obtain ⟨_,_,_,z,w,hw⟩ := modulusWitness hl ht hr he hu bl (ba.trans hb)
    (by nlinarith : B^2 ≤ l^2+2*ρ+η)
  exact ⟨B,z,w,bl,ba.trans hb,gap,hw⟩

theorem jointRadius {n m x y a b C : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hp : n*x^2+m*a^2 ≤ C) (hq : n*y^2+m*b^2 ≤ C) :
    n*(x-y)^2+m*(a-b)^2 ≤ 4*C := by
  nlinarith only [hp,hq,mul_nonneg hn (sq_nonneg (x+y)),mul_nonneg hm (sq_nonneg (a+b))]

end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real

theorem adaptiveChain {ι κ : Type} [Fintype ι] [Fintype κ]
    (p q : ι → ℝ) (a b : ι → κ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j)
    (hs : ∀ i, ∑ j, a i j = 1) :
    (∑ i, ∑ j, p i*a i j*Real.log ((p i*a i j)/(q i*b i j))) =
      (∑ i, p i*Real.log (p i/q i)) +
        ∑ i, p i*(∑ j, a i j*Real.log (a i j/b i j)) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  calc
    _ = ∑ j, ((p i*Real.log (p i/q i))*a i j +
        p i*(a i j*Real.log (a i j/b i j))) := by
      refine sum_congr rfl ?_
      intro j _
      rw [mul_div_mul_comm, Real.log_mul (div_pos (hp i) (hq i)).ne'
        (div_pos (ha i j) (hb i j)).ne']
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs, mul_one]

theorem adaptiveCost {n m r a c k D : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hc : 0 < c) (hk : 0 < k) (h : D ≤ r*n+a*m) :
    D ≤ max (r/c) (a/k)*(c*n+k*m) := by
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hc).mp (le_max_left _ _)) hn)
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp (le_max_right _ _)) hm))

theorem fixedAnchor {l B ρ e : ℝ} (hl : 0 ≤ l) (hb : l ≤ B)
    (hu : B ≤ 1/2) (hr : 0 ≤ ρ) (he : 0 ≤ e) (h : B^2 ≤ l^2+2*ρ+e) :
    let w := min (1/4) (l^2+ρ)
    let z := max w (B^2-ρ)
    0 ≤ w ∧ w ≤ 1/4 ∧ 0 ≤ z ∧ z ≤ 1/4 ∧
      |w-l^2| ≤ ρ ∧ |z-B^2| ≤ ρ ∧ |z-w| ≤ e := by
  have a : l^2 ≤ B^2 := by nlinarith
  have b : B^2 ≤ 1/4 := by nlinarith
  dsimp only
  rcases le_total (1/4 : ℝ) (l^2+ρ) with h1|h1
  · rw [min_eq_left h1, max_eq_left (by linarith : B^2-ρ ≤ 1/4)]
    simp only [abs_le]
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  · rw [min_eq_right h1]
    rcases le_total (l^2+ρ) (B^2-ρ) with h2|h2
    · rw [max_eq_right h2]
      simp only [abs_le]
      refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
    · rw [max_eq_left h2]
      simp only [abs_le]
      refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real

theorem screeningCut {s ε : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/2) (he : 0 < ε) :
    (oddsOf s ≤ 1+ε ∧ 1+ε ≤ oddsOf s+ε) ↔ s ≤ ε/(2+ε) := by
  unfold oddsOf
  rw [div_le_iff₀ (by linarith : 0 < 1-s), le_div_iff₀ (by linarith : 0 < 2+ε)]
  have h : 1 ≤ (1+s)/(1-s) := (le_div_iff₀ (by linarith : 0 < 1-s)).mpr (by linarith)
  constructor
  · intro h1; linarith [h1.1]
  · intro h1; constructor <;> linarith

theorem screeningBudget {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2) (R : ℕ) :
    (∑ j ∈ range R, p^j) ≤ 2 ∧ (∑ j ∈ range R, p^(j+1)) ≤ 2*p := by
  have h : (∑ j ∈ range R, p^j) + 2*p^R ≤ 2 := by
    induction R with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hu (pow_nonneg hp n)]
  have h1 : (∑ j ∈ range R, p^j) ≤ 2 := by linarith [pow_nonneg hp R]
  refine ⟨h1, ?_⟩
  simp only [pow_succ, ← sum_mul]
  exact mul_le_mul_of_nonneg_right h1 hp

theorem screeningCost {p C D : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (hc : 0 < C) (hd : 0 < D) (R : ℕ)
    (lo : 2^R*C < D) (hi : D ≤ 2^(R+1)*C) :
    (R+1:ℝ)*C+D ≤ 2*D ∧
    (∑ j ∈ range (R+1), p^j)*C+p^(R+1)*D ≤ 3*C := by
  have h : (R:ℝ)+1 ≤ 2^R := by
    clear lo hi
    induction R with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have q := mul_le_mul_of_nonneg_right h hc.le
  have s := mul_le_mul_of_nonneg_right (screeningBudget hp hu (R+1)).1 hc.le
  have v : p^(R+1)*D ≤ C := by
    calc
      _ ≤ (1/2:ℝ)^(R+1)*(2^(R+1)*C) :=
        mul_le_mul (pow_le_pow_left₀ hp hu _) hi hd.le (by positivity)
      _ = C := by rw [← mul_assoc, ← mul_pow]; norm_num
  constructor <;> linarith

end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real

theorem capPenalty {u z ρ l a b : ℝ} (hr : 0 ≤ ρ)
    (hu : u = l^2+ρ) (hz : u ≤ z) (ht : z ≤ 1) (ha : z-ρ ≤ a*b) :
    (2*l)^2/(1+u)^2 ≤ (a+b)^2/(1+z)^2 := by
  have h : 0 ≤ u := hu.symm ▸ (by positivity : 0 ≤ l^2+ρ)
  have g := h.trans hz
  have p : 0 ≤ 1-z*u+ρ*(2+u+z) := by
    have q : z*u ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hz g]
    exact add_nonneg (by linarith) (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = 4*(u-ρ)*(1+z)^2 := by rw [hu]; ring
    _ ≤ 4*(z-ρ)*(1+u)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) p]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (a-b)]) (sq_nonneg _)

theorem stationarySign {z w d b : ℝ} (hw : d ≤ w) (hz : -1 ≤ z)
    (root : (w-d)*(1+w) = 2*b^2*(1-d)) :
    (1-d)*((1+z)^2-4*b^2)-(1+d)*(1-z^2) =
      2*(z-w)*(1+z+(w-d)) ∧ 0 ≤ 1+z+(w-d) := by
  constructor <;> nlinarith

theorem pairedPenalty {x y : ℝ} (h : x ≤ y) (hy : y < 1) :
    -Real.log (1-x) ≤ -Real.log (1-y) :=
  neg_le_neg (Real.log_le_log (by linarith) (by linarith))

end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real

theorem symmetricCells {l ρ z : ℝ} (hl : 0 < l) (hu : l ≤ 1/2)
    (hr : 0 ≤ ρ) (hs : 2*l-1 ≤ z) (he : l^2-ρ ≤ z)
    (ht : z ≤ 1) (hc : z ≤ 1/4+ρ) :
    let m := √(max (l^2) (z-ρ))
    l ≤ m ∧ m ≤ 1/2 ∧ |z-m*m| ≤ ρ ∧
      ∀ i j, 0 ≤ (1+bit i*m+bit j*m+bit i*bit j*z)/4 := by
  let m := √(max (l^2) (z-ρ))
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have h : m^2 = max (l^2) (z-ρ) := Real.sq_sqrt (le_max_of_le_left (sq_nonneg _))
  have h1 : l^2 ≤ m^2 := h.symm ▸ le_max_left _ _
  have h2 : z-ρ ≤ m^2 := h.symm ▸ le_max_right _ _
  have h3 : m^2 ≤ 1/4 := h.le.trans (max_le (by nlinarith) (by linarith))
  have h4 : m^2 ≤ z+ρ := h.le.trans (max_le (by linarith) (by linarith))
  have h5 : m^2 ≤ ((1+z)/2)^2 := h.le.trans (max_le
    (by nlinarith) (by nlinarith [sq_nonneg (1-z)]))
  refine ⟨le_of_sq_le_sq h1 hm, le_of_sq_le_sq (by nlinarith : m^2 ≤ (1/2:ℝ)^2)
    (by norm_num), ?_, cellBack hm hm ?_ ?_⟩
  · change |z-m*m| ≤ ρ
    rw [abs_le]; constructor <;> nlinarith
  · linarith [le_of_sq_le_sq h5 (by linarith)]
  · rw [sub_self, abs_zero]; linarith

theorem symmetricProducts {l ρ z a b v s : ℝ} (hl : 0 < l)
    (ha : l ≤ a) (hb : l ≤ b) (hz : z-ρ ≤ a*b) (hv : 0 ≤ v) (hs : v ≤ s) :
    let m := √(max (l^2) (z-ρ))
    (1+z+s*(a+b))*(1+z-s*(a+b)) ≤ (1+z+2*v*m)*(1+z-2*v*m) ∧
    (1-z+s*(a-b))*(1-z-s*(a-b)) ≤ (1-z)^2 := by
  let m := √(max (l^2) (z-ρ))
  have h : m^2 ≤ a*b := (Real.sq_sqrt (le_max_of_le_left (sq_nonneg l) :
    0 ≤ max (l^2) (z-ρ))).le.trans (max_le (by nlinarith) hz)
  have q : 2*m ≤ a+b := le_of_sq_le_sq (by nlinarith [sq_nonneg (a-b)]) (by linarith)
  have r : 0 ≤ m := Real.sqrt_nonneg _
  have j : 2*v*m ≤ s*(a+b) := by
    nlinarith [mul_le_mul_of_nonneg_left q hv, mul_le_mul_of_nonneg_right hs (show 0 ≤ a+b by linarith)]
  constructor
  · dsimp only [m] at j r
    nlinarith only [pow_le_pow_left₀ (by positivity) j 2]
  · nlinarith only [sq_nonneg (s*(a-b))]

end Boundless.Curated.CS_H_CI_0051.Exact
end
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Exact
open Finset Real

theorem leftMass {x y b : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (hb : 0 ≤ b) (hu : b ≤ x^2) :
    √(x^2-b)-x ≤ √(y^2-b)-y := by
  have p := Real.sq_sqrt (sub_nonneg.mpr hu)
  have q := Real.sq_sqrt (show 0 ≤ y^2-b by nlinarith)
  have s : √(x^2-b) ≤ x := le_of_sq_le_sq (by linarith) hx
  have t := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr s)
  have w : √(x^2-b)+(y-x) ≤ √(y^2-b) :=
    le_of_sq_le_sq (by nlinarith only [p,q,t]) (by positivity)
  linarith

theorem rightPenalty {u z ρ : ℝ} (hu : 0 ≤ u) (hz : u ≤ z)
    (ht : z ≤ 1) (hr : 0 ≤ ρ) :
    (u-ρ)/(1+u)^2 ≤ (z-ρ)/(1+z)^2 := by
  have g := hu.trans hz
  have p : 0 ≤ 1-z*u+ρ*(2+u+z) := by
    have q : z*u ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hz g]
    exact add_nonneg (by linarith) (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hz) p]

theorem tiltedOrder {x y z u : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (hz : z ≤ u) (hu : u ≤ 1) :
    x/(x+1-z) ≤ y/(y+1-u) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hu),
    mul_nonneg hx.le (sub_nonneg.mpr hz)]

#print axioms leftMass
#print axioms rightPenalty
#print axioms tiltedOrder
end Boundless.Curated.CS_H_CI_0051.Exact
