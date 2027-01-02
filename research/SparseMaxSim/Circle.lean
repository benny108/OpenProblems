import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/- Bin Huang (@benny108), assisted by OpenAI Codex. -/
open Real Filter Topology
noncomputable section
namespace SparseMaxSim

-- Integrated absolute error of one retained cell.
def cell (a h : ℝ) := ∫ x in a..a+h, |cos x - cos (a+h/2)|

lemma cell_eq (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) (ht : a+h ≤ π/2) :
    cell a h = (cos a - cos (a+h)) * tan (h/4) := by
  let c := a+h/2
  have ac : a ≤ c := by unfold c; linarith
  have cb : c ≤ a+h := by unfold c; linarith
  have f : Continuous (fun x => |cos x - cos c|) :=
    (continuous_cos.sub continuous_const).abs
  have left : (∫ x in a..c, |cos x - cos c|) =
      ∫ x in a..c, cos x - cos c := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ac]
    intro x hx
    change a ≤ x ∧ x ≤ c at hx
    exact abs_of_nonneg (sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi
      (ha.trans hx.1) (by linarith) hx.2))
  have right : (∫ x in c..a+h, |cos x - cos c|) =
      ∫ x in c..a+h, cos c - cos x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le cb]
    intro x hx
    change c ≤ x ∧ x ≤ a+h at hx
    have hc := cos_le_cos_of_nonneg_of_le_pi (ha.trans ac)
      (show x ≤ π by linarith [hx.2]) hx.1
    exact (abs_of_nonpos (sub_nonpos.mpr hc)).trans (neg_sub _ _)
  unfold cell
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (f.intervalIntegrable a c) (f.intervalIntegrable c (a+h)), left, right,
    intervalIntegral.integral_sub (continuous_cos.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_cos.intervalIntegrable _ _), integral_cos, integral_cos,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  have cp : cos (h/4) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have aux : 1 - cos (h/2) = sin (h/2) * tan (h/4) := by
    rw [show h/2 = 2*(h/4) by ring, cos_two_mul, sin_two_mul, tan_eq_sin_div_cos]
    field_simp
    nlinarith [sin_sq_add_cos_sq (h/4)]
  rw [show a = c-h/2 by unfold c;ring, show c-h/2+h = c+h/2 by ring,
      sin_sub c (h/2), sin_add c (h/2), cos_sub c (h/2), cos_add c (h/2)]
  linear_combination 2 * sin c * aux

def width (K : ℕ) : ℝ := π / 2 / K

-- Uniform angular density, disjoint cell interiors and a zero-filled tail.
def risk (B K : ℕ) : ℝ :=
  (2/π) * ((∑ j ∈ Finset.range B, cell (j * width K) (width K)) +
    ∫ x in (B:ℝ)*width K..π/2, |cos x|)

lemma scale (K : ℕ) (hk : 0 < K) : (K:ℝ)*width K = π/2 := by
  unfold width
  have : (K:ℝ) ≠ 0 := by positivity
  field_simp

theorem formula (B K : ℕ) (hk : 0 < K) (hb : B ≤ K) :
    risk B K = 2/π * ((1-cos (B*width K))*tan (width K/4) + (1-sin (B*width K))) := by
  let h := width K
  have hp : 0 < h := by unfold h width; positivity
  have bd (n : ℕ) (hn : n ≤ K) : (n:ℝ)*h ≤ π/2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hp.le).trans_eq (scale K hk)
  have sum (n : ℕ) (hn : n ≤ K) : (∑ j ∈ Finset.range n, cell (j*h) h) =
      (1-cos (n*h))*tan (h/4) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have b := bd _ hn
      rw [Nat.cast_succ, add_mul, one_mul] at b
      rw [Finset.sum_range_succ, ih (by omega), cell_eq _ _ (by positivity) hp b,
        Nat.cast_succ, add_mul, one_mul]
      ring
  have tail : (∫ x in (B:ℝ)*h..π/2, |cos x|) = ∫ x in (B:ℝ)*h..π/2, cos x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (bd B hb)]
    intro x hx
    change (B:ℝ)*h ≤ x ∧ x ≤ π/2 at hx
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc
      ⟨by linarith [hx.1, show 0 ≤ (B:ℝ)*h by positivity, pi_pos],hx.2⟩)
  unfold risk
  rw [sum B hb, tail, integral_cos, sin_pi_div_two]

theorem fixed_limit (B : ℕ) : Tendsto (risk B) atTop (𝓝 (2/π)) := by
  have hz : Tendsto width atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := hz.const_mul (B:ℝ)
  have t := (continuousAt_tan.mpr (show cos (0/4) ≠ 0 by simp)).tendsto.comp
    (hz.div_const 4)
  have l := (((tendsto_const_nhds (x := (1:ℝ))).sub
    (continuous_cos.continuousAt.tendsto.comp h)).mul t).add
      ((tendsto_const_nhds (x := (1:ℝ))).sub (continuous_sin.continuousAt.tendsto.comp h))
  apply Tendsto.congr' _ (show Tendsto (fun k => 2/π *
    ((1-cos (B*width k))*tan (width k/4)+(1-sin (B*width k)))) atTop (𝓝 (2/π)) by
      simpa [Function.comp_def] using l.const_mul (2/π))
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop 0] with k bk hk
  exact (formula B k hk bk).symm

private lemma pi_bounds : 3 < π ∧ π < 4 := by
  constructor
  · have a := Real.sin_lt (show 0 < π/6 by positivity)
    rw [sin_pi_div_six] at a
    linarith
  · have a := arctan_lt_self (show (0:ℝ) < 1 by norm_num)
    rw [arctan_one] at a
    linarith

private lemma gap (x y : ℝ) (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1/20) :
    tan x - tan y ≤ (104/100)*(x-y) := by
  have c (z : ℝ) (a : 0 ≤ z) (b : z ≤ 1/20) : 99/100 ≤ cos z := by
    nlinarith [one_sub_sq_div_two_le_cos (x := z)]
  have cx := c x (by linarith) hx
  have cy := c y hy (by linarith)
  have p : 0 < cos x * cos y := mul_pos (by linarith) (by linarith)
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_sub_div _ _ (by linarith) (by linarith),
      div_le_iff₀ p]
  have l : 1 ≤ 104/100 * (cos x * cos y) := by nlinarith
  have t := Real.sin_le (sub_nonneg.mpr hxy)
  rw [sin_sub] at t
  nlinarith [mul_le_mul_of_nonneg_right l (sub_nonneg.mpr hxy)]

private lemma angular (u y x : ℝ) (hu : 0 < u) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hx : x ≤ 1/20) (hs : 4*y ≤ u) (hd : x-y ≤ 7/40*u^2) (hπ : u ≤ π/2) :
    tan x < (1-sin u)*tan y + (1-cos u) := by
  have gy := gap y 0 le_rfl hy (by linarith)
  have gx := gap x 0 le_rfl (hy.trans hxy) hx
  rw [tan_zero] at gy gx
  have ty : 0 ≤ tan y := hy.trans (Real.le_tan hy (by linarith [pi_bounds.1]))
  by_cases h : u ≤ 1
  · have z := (abs_le.mp (Real.cos_bound (x:=u) (by rwa [abs_of_pos hu]))).2
    rw [abs_of_pos hu] at z
    have q : u^4 ≤ u^2 := by nlinarith [sq_nonneg u, show u^2 ≤ 1 by nlinarith]
    have lo : 44/100 * u^2 < 1-cos u := by nlinarith [sq_pos_of_pos hu]
    have g := gap x y hy hxy hx
    have g' : tan x - tan y ≤ 182/1000*u^2 := by linarith
    have s := mul_le_mul_of_nonneg_right (Real.sin_le hu.le) ty
    have y' : tan y ≤ 26/100*u := by linarith
    have zz := mul_le_mul_of_nonneg_left y' hu.le
    have z' : 447/1000*u^2 ≤ 1-cos u := by nlinarith
    nlinarith [sq_pos_of_pos hu]
  · have z := (abs_le.mp (Real.cos_bound (x:=(1:ℝ)) (by norm_num))).2
    norm_num at z
    have m := cos_le_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 1 by norm_num)
      (show u ≤ π by linarith) (le_of_not_ge h)
    linarith [mul_nonneg (sub_nonneg.mpr (sin_le_one u)) ty]

-- An explicit threshold, stronger than eventual uniqueness.
theorem unique_min (B K : ℕ) (hb : 20 ≤ B) (hk : B < K) :
    risk B B < risk B K := by
  have b : (20:ℝ) ≤ B := by exact_mod_cast hb
  have bp : 0 < (B:ℝ) := by linarith
  have k : (B:ℝ)+1 ≤ K := by exact_mod_cast hk
  have kp : 0 < (K:ℝ) := by linarith
  have e := scale B (by omega)
  have f := scale K (by omega)
  have wh : 0 < width K := by unfold width; positivity
  have wb : 0 < width B := by unfold width; positivity
  let u := π/2 - B*width K
  have us : width K ≤ u := by
    unfold u
    nlinarith [mul_le_mul_of_nonneg_right k wh.le]
  have up := wh.trans_le us
  have um : u ≤ π/2 := sub_le_self _ (mul_pos bp wh).le
  have ub : (10:ℝ)/7 ≤ B*u := by
    by_cases a : u ≤ 1/14
    · have z := mul_le_mul_of_nonneg_left us bp.le
      have v : (B:ℝ)*width K = π/2-u := by unfold u;ring
      linarith [pi_bounds.1]
    · nlinarith
  have eq : (B:ℝ)*(width B-width K) = u := by unfold u;rw [mul_sub,e]
  have small : width B/4 ≤ 1/20 := by nlinarith [pi_bounds.2]
  have d : width B/4-width K/4 ≤ 7/40*u^2 := by
    apply le_of_mul_le_mul_left _ bp
    linarith [mul_le_mul_of_nonneg_right ub up.le]
  have g := angular u (width K/4) (width B/4) up (by positivity)
    (by nlinarith) small (by linarith) d um
  rw [formula B B (by omega) le_rfl, formula B K (by omega) hk.le,e,
      cos_pi_div_two,sin_pi_div_two, show (B:ℝ)*width K = π/2-u by unfold u;ring,
      cos_pi_div_two_sub u, sin_pi_div_two_sub u]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  linarith

#print axioms formula
#print axioms fixed_limit
#print axioms unique_min
end SparseMaxSim
