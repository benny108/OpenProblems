import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0051. Closed-form bounds with two proxies and independent audits.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Audit
open Finset
variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)
theorem total (n : ℕ) (p : S → ℝ) : ∑ x, iid n p x = (∑ i, p i)^n := by
  simpa [iid] using (Fintype.prod_sum (κ:=fun _ : Fin n => S) (fun _ i => p i)).symm

def mean (ν f : S → ℝ) := ∑ x, ν x * f x
theorem moment (p z : S → ℝ) (sp : ∑ i, p i = 1) (sz : ∑ i, p i*z i = 0) (n : ℕ) :
    ∑ s, iid n p s * (∑ i, z (s i))^2 = (n:ℝ)*∑ i, p i*z i^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let F := fun s : Fin (n+1) → S => iid (n+1) p s * (∑ i, z (s i))^2
    have e (x : S) (s : Fin n → S) :
        F (Fin.cons x s) = iid n p s * (p x*z x^2) +
        (2*iid n p s*(∑ i, z (s i))) * (p x*z x) + iid n p s * (∑ i, z (s i))^2 * p x := by
      unfold F iid
      rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      ring
    change ∑ s, F s = _
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => S)).sum_comp F,Fintype.sum_prod_type,sum_comm]
    change ∑ s : Fin n → S, ∑ x : S, F (Fin.cons x s) = _
    simp only [e,sum_add_distrib,← mul_sum,sz,sp,mul_zero,add_zero,mul_one]
    rw [← sum_mul,total,sp,one_pow,ih,Nat.cast_succ]
    ring

theorem variance (p z : S → ℝ) (sp : ∑ i, p i = 1) (n : ℕ) :
    ∑ s, iid n p s * ((∑ i, z (s i)) - n * mean p z)^2 ≤ (n:ℝ)*∑ i, p i*z i^2 := by
  let m := mean p z
  have cm : ∑ i, p i*(z i-m) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sp,one_mul,m,mean,sub_self]
  have a := moment p (fun i => z i-m) sp cm n
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  rw [a]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have b (i : S) : p i*(z i-m)^2 = p i*z i^2 - 2*m*(p i*z i) + p i*m^2 := by ring
  simp only [b,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sp]
  unfold m mean
  nlinarith [sq_nonneg (∑ i, p i*z i)]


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

def avg {n : ℕ} (f : S → ℝ) (x : Fin n → S) := (∑ i, f (x i))/(n:ℝ)
def miss {n : ℕ} (f : S → ℝ) (μ r : ℝ) (x : Fin n → S) : ℝ :=
  if |avg f x - μ| ≤ r then 0 else 1

theorem tailBound (n : ℕ) (p f : S → ℝ) (μ r α : ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hm : mean p f = μ) (hf : ∀ i, f i ^ 2 = 1)
    (hr : 0 < r) (hα : 0 ≤ α)
    (hn : (n=0 ∧ |μ| ≤ r) ∨ 1 ≤ α*n*r^2) :
    mean (iid n p) (miss f μ r) ≤ α := by
  by_cases h : n = 0
  · subst n
    have hb : |μ| ≤ r := by exact (hn.resolve_right (by norm_num)).2
    simpa [mean,miss,avg,hb] using hα
  have hN : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have h1 := hn.resolve_left (fun a => h a.1)
  have hv := variance p f sp n
  simp only [hm,hf,mul_one,sp] at hv
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)*r)^2 by positivity)
  unfold mean
  rw [sum_mul]
  refine le_trans ?_ (hv.trans ?_)
  · refine sum_le_sum fun x _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hp _)
    unfold miss
    split
    · rw [zero_mul]
      exact sq_nonneg _
    rename_i hx
    rw [one_mul,← sq_abs (_-_)]
    apply pow_le_pow_left₀ (by positivity)
    have he : (∑ i, f (x i)) - n * μ = (n:ℝ)*(avg f x - μ) := by
      unfold avg
      rw [mul_sub,mul_div_cancel₀ _ hN.ne']
    rw [he,abs_mul,abs_of_pos hN]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) hN.le
  · linarith [mul_le_mul_of_nonneg_left h1 hN.le]

variable {U : Type} [Fintype U]
def joint (p : S → ℝ) (q : U → ℝ) (s : S × U) := p s.1 * q s.2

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

/-- A distribution-free finite-sample guarantee using second moments.
The four summaries are sign products TA, TB, AB and TU. For zero audits
take u = 1, so the audit cap cannot restrict the estimate if τ ≤ 1. -/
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
    (hn : 4 ≤ α*n*r^2) (hm : (m=0 ∧ τ ≤ u) ∨ 4 ≤ α*m*u^2) :
    risk (n:=n) (m:=m) p q X Y Z W l τ ρ r u t ≤ α := by
  have kn : 1 ≤ α/4*n*r^2 := by linarith
  have km : (m=0 ∧ |t| ≤ u) ∨ 1 ≤ α/4*m*u^2 := by
    rw [abs_of_nonneg ht]
    exact hm.imp (fun h => ⟨h.1,hu.trans h.2⟩) (fun _ => by linarith)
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

/- The observed summaries are (TA,TB) and TU. The product of the two
routine summaries equals AB. Integrating out the random treatment error
gives a mixture of the proxy error law and its simultaneous sign flip. -/
abbrev Pair := Bool × Bool
def bit (i : Bool) : ℝ := if i then 1 else -1
def first (o : Pair) := bit o.1
def second (o : Pair) := bit o.2
def both (o : Pair) := first o*second o
def pairLaw (a b c : ℝ) (o : Pair) := (1+a*first o+b*second o+c*both o)/4
def auditLaw (t : ℝ) (i : Bool) := (1+t*bit i)/2
def routineLaw (t a b c : ℝ) (o : Pair) :=
  auditLaw t true * pairLaw a b c o + auditLaw t false * pairLaw a b c (!o.1,!o.2)

theorem proxyCoverage (n m : ℕ) (l τ ρ r u t a b c α : ℝ)
    (hl : 0 < l) (ha : l ≤ a) (hb : l ≤ b) (ht : 0 ≤ t) (hu : t ≤ τ)
    (hτ : τ < 1) (hc : |c-a*b| ≤ ρ) (hcell : ∀ o, 0 ≤ pairLaw a b c o)
    (hr : 0 < r) (hu' : 0 < u) (hα : 0 < α)
    (hn : 4 ≤ α*n*r^2) (hm : (m=0 ∧ τ ≤ u) ∨ 4 ≤ α*m*u^2) :
    risk (n:=n) (m:=m) (routineLaw t a b c) (auditLaw t) first second both bit l τ ρ r u t ≤ α := by
  have hq (i : Bool) : 0 ≤ auditLaw t i := by cases i <;> simp [auditLaw,bit] <;> linarith
  have hp (o : Pair) : 0 ≤ routineLaw t a b c o :=
    add_nonneg (mul_nonneg (hq _) (hcell _)) (mul_nonneg (hq _) (hcell _))
  refine coverage n m _ _ _ _ _ _ _ _ _ _ _ _ a b c _ hp ?_ hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hl ha hb ht hu hc hr hu' hα hn hm
  · simp [Fintype.sum_prod_type,routineLaw,auditLaw,pairLaw,both,first,second,bit]
    ring
  · simp [auditLaw,bit]
    ring
  · simp [mean,Fintype.sum_prod_type,routineLaw,auditLaw,pairLaw,both,first,second,bit]
    ring
  · simp [mean,Fintype.sum_prod_type,routineLaw,auditLaw,pairLaw,both,first,second,bit]
    ring
  · simp [mean,Fintype.sum_prod_type,routineLaw,auditLaw,pairLaw,both,first,second,bit]
    ring
  · simp [mean,auditLaw,bit]
    ring
  · intro o
    simp [first,bit]
  · intro o
    simp [second,bit]
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> norm_num [both,first,second,bit]
  · intro i
    cases i <;> norm_num [bit]

def oddsBound (v : ℝ) := (1+v)/(1-v)

/-- On the coverage event the odds multiplier is conservative.
The excess on the odds scale is at most eight times the alignment width. -/
theorem oddsGuarantee {l τ ρ r q x y z w t : ℝ}
    (hτ : τ ≤ 1/2)
    (h : t ≤ upper l τ ρ r q x y z w)
    (he : upper l τ ρ r q x y z w ≤ t+width l τ ρ r q t) :
    oddsBound t ≤ oddsBound (upper l τ ρ r q x y z w) ∧
    oddsBound (upper l τ ρ r q x y z w) ≤ oddsBound t + 8*width l τ ρ r q t := by
  let s := upper l τ ρ r q x y z w
  have hs : s ≤ τ := le_trans (min_le_left _ _) (min_le_left _ _)
  change t ≤ s at h
  change s ≤ t + _ at he
  have pt : 0 < 1-t := by linarith
  have ps : 0 < 1-s := by linarith
  change oddsBound t ≤ oddsBound s ∧ oddsBound s ≤ _
  constructor
  · exact (div_le_div_iff₀ pt ps).mpr (by linarith)
  rw [← sub_le_iff_le_add']
  unfold oddsBound
  rw [div_sub_div _ _ ps.ne' pt.ne']
  apply (div_le_iff₀ (mul_pos ps pt)).mpr
  have k : 1/4 ≤ (1-s)*(1-t) := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-s by linarith) (show 0 ≤ 1/2-t by linarith)]
  have hw : 0 ≤ width l τ ρ r q t := by linarith
  linarith [mul_le_mul_of_nonneg_left k hw]
#print axioms proxyCoverage
#print axioms oddsGuarantee
end Boundless.Curated.CS_H_CI_0051.Audit
