import Width351
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace StreamDR
open Real
noncomputable section
inductive Run : ℝ → ℝ → ℝ → Prop
| start : Run 0 0 0
| step {H R V : ℝ} (prev : Run H R V) (h D a : ℝ)
    (one : 1 ≤ D) (fits : H+h^2 ≤ D^2) (small : D ≤ 2*√(1+(H+h^2)))
    (cost : (|a|+h^2/D)^2 ≤ 4*h^2/D^2) :
    Run (H+h^2) (R+h^2/D) (V+(|a|+h^2/D)^2)
lemma charge (H h D : ℝ) (p : 0 ≤ H) (one : 1 ≤ D) (fits : H+h^2 ≤ D^2) :
    4*h^2/D^2 ≤ 8*(log (1+(H+h^2))-log (1+H)) := by
  have u : 0 < 1+H := by positivity
  have v : 0 < 1+(H+h^2) := by positivity
  have t := log_le_sub_one_of_pos (div_pos u v)
  rw [log_div u.ne' v.ne'] at t
  have k : 4*h^2/D^2 ≤ 8*(h^2/(1+(H+h^2))) := by
    have pos : 0 < D := by linarith
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) v]
    nlinarith [mul_le_mul_of_nonneg_left (show 1+(H+h^2) ≤ 2*D^2 by nlinarith) (sq_nonneg h)]
  have e : (1+H)/(1+(H+h^2)) + h^2/(1+(H+h^2)) = 1 := by
    rw [← add_div,add_assoc,div_self v.ne']
  linarith
theorem accounting {H R V : ℝ} (run : Run H R V) :
    0 ≤ H ∧ 0 ≤ R ∧ H ≤ R*(2*√(1+H)) ∧ V ≤ 8*log (1+H) := by
  induction run with
  | start => simp
  | @step H R V prev h D a one fits small cost ih =>
    obtain ⟨p,q,b,c⟩ := ih
    have pos : 0 < D := by linarith
    refine ⟨by positivity,by positivity,?_,by linarith [charge H h D p one fits]⟩
    rw [add_mul]
    apply add_le_add
    · exact b.trans (mul_le_mul_of_nonneg_left (by
        have := Real.sqrt_le_sqrt (show 1+H ≤ 1+(H+h^2) by nlinarith)
        linarith) q)
    · exact (div_mul_cancel₀ (h^2) pos.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left small (by positivity))
#print axioms StreamDR.accounting
theorem shrink {H R V : ℝ} (run : Run H R V) (large : 1 ≤ H)
    (eps : ℝ) (pe : 0 < eps) (info : (272/eps)^4 ≤ 1+H) :
    0 < R ∧ (4+2*V)/R ≤ eps := by
  obtain ⟨p,q,b,c⟩ := accounting run
  let z := √(1+H)
  let u := √z
  have zp : 0 < z := by unfold z;positivity
  have up : 0 < u := by unfold u;positivity
  have z2 : z^2 = 1+H := Real.sq_sqrt (by positivity)
  have u2 : u^2 = z := Real.sq_sqrt zp.le
  have u4 : u^4 = 1+H := by rw [show (4:ℕ)=2*2 by decide,pow_mul,u2,z2]
  have u1 : 1 ≤ u := by
    have z1 : 1 ≤ z := by nlinarith
    nlinarith
  have e : 272/eps ≤ u := by
    by_contra! h
    have l := pow_lt_pow_left₀ h up.le (by decide : (4:ℕ) ≠ 0)
    linarith
  have r : z ≤ 4*R := by
    change H ≤ R*(2*z) at b
    apply le_of_mul_le_mul_right _ zp
    nlinarith
  have pr : 0 < R := by linarith
  have l := log_le_sub_one_of_pos up
  rw [← u4,log_pow] at c
  norm_num at c
  refine ⟨pr, (div_le_iff₀ pr).mpr ?_⟩
  have m := mul_le_mul_of_nonneg_right ((div_le_iff₀ pe).mp e) up.le
  have w := mul_le_mul_of_nonneg_left (show u^2 ≤ 4*R by linarith) pe.le
  linarith
#print axioms StreamDR.shrink
lemma fromPolicy {H R V : ℝ} (run : Run H R V) (h D q u v a y : ℝ)
    (ph : 0 < h) (low : h ≤ q*(1-q)) (hq : unit q) (hu : unit u)
    (hv : unit v) (ha : unit a) (hy : unit y)
    (one : 1 ≤ D) (fits : H+h^2 ≤ D^2) (least : D = 1 ∨ (D/2)^2 < H+h^2) :
    let r := h^2/D
    let s := r/(q*(1-q))
    let z := s*((a-q)*(y-blend q u v))
    0 < s ∧ s ≤ 1/4 ∧ s*(q*(1-q)) = r ∧ |z|+r ≤ 1/2 ∧
      Run (H+h^2) (R+r) (V+(|z|+r)^2) := by
  have H0 := (accounting run).1
  have dd : 0 < D := by linarith
  have pq := ph.trans_le low
  have h4 : h ≤ 1/4 := by nlinarith [sq_nonneg (q-1/2)]
  have sm : D ≤ 2*√(1+(H+h^2)) := by
    have t := Real.sq_sqrt (by positivity : 0 ≤ 1+(H+h^2))
    have n := Real.sqrt_nonneg (1+(H+h^2))
    rcases least with l|l <;> nlinarith
  let r := h^2/D
  let s := r/(q*(1-q))
  have ps : 0 < s := div_pos (by unfold r;positivity) pq
  have bs : s ≤ h/D := by
    apply (div_le_iff₀ pq).mpr
    unfold r
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) dd.le
  have br : r ≤ h/D := div_le_div_of_nonneg_right (by nlinarith) dd.le
  have small : h/D ≤ 1/4 := (div_le_iff₀ dd).mpr (by linarith)
  unfold unit at *
  have B : 0 ≤ blend q u v ∧ blend q u v ≤ 1 := by
    unfold blend
    constructor <;> nlinarith [hq.1,hq.2,hu.1,hu.2,hv.1,hv.2]
  have w := prodBound (a-q) (y-blend q u v) (by constructor <;> linarith [ha.1,ha.2,hq.1,hq.2])
    (by constructor <;> linarith [hy.1,hy.2,B.1,B.2])
  have z : |s*((a-q)*(y-blend q u v))| ≤ s := by
    rw [abs_mul,abs_of_pos ps]
    exact mul_le_of_le_one_right ps.le (abs_le.mpr w)
  refine ⟨ps,bs.trans small,div_mul_cancel₀ _ pq.ne',?_,Run.step run h D _ one fits sm ?_⟩
  · change |s*((a-q)*(y-blend q u v))|+r ≤ 1/2
    linarith
  · rw [show 4*h^2/D^2 = (2*(h/D))^2 by rw [mul_pow,div_pow];ring]
    apply pow_le_pow_left₀ (by positivity)
    change |s*((a-q)*(y-blend q u v))|+r ≤ 2*(h/D)
    linarith
#print axioms StreamDR.fromPolicy
