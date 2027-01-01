import Point346
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Honest
open Real
noncomputable section
variable {D I J : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def cube (I : Type) := Set.Icc (fun _ : I => (-1:ℝ)) (fun _ => 1)
omit [Fintype I] [DecidableEq I] in
lemma box : Class (cube I) := by
  constructor
  · exact isCompact_Icc
  · exact ⟨fun _ => by norm_num,fun _ => by norm_num⟩
  · intro f hf
    exact ⟨fun i => neg_le_neg (hf.2 i),fun i => by simpa using neg_le_neg (show -1 ≤ f i from hf.1 i)⟩
  · intro f hf g hg t ht hu
    constructor
    · intro i
      change -1 ≤ f i + t*(g i-f i)
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (show -1 ≤ f i from hf.1 i)),
        mul_nonneg ht.le (sub_nonneg.mpr (show -1 ≤ g i from hg.1 i))]
    · intro i
      change f i + t*(g i-f i) ≤ 1
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (show f i ≤ 1 from hf.2 i)),
        mul_nonneg ht.le (sub_nonneg.mpr (show g i ≤ 1 from hg.2 i))]
  · intro f h i
    exact abs_le.mpr ⟨h.1 i,h.2 i⟩
theorem pointLower (x : D → J → I) (k : I) (d : D → ℝ) (nd : ∀ i, 0 ≤ d i)
    (hd : ∑ i, d i = 1) (m : ℝ) (hm : ∑ i, d i * counts (x i) k = m)
    (r : D → (J → Bool) → ℝ) (nr : ∀ i u, 0 ≤ r i u) (hr : ∀ i, ∑ u, r i u = 1)
    (lo hi : D × ((J → Bool) × (J → Bool)) → ℝ)
    (cover : ∀ g ∈ cube I, miss (experiment d x r g) (g k) lo hi ≤ 1/20) :
    ∃ g ∈ cube I, 1 / √(1+m) / 6 ≤ length (experiment d x r g) lo hi := by
  have n : 0 ≤ m := hm ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (nd i) (countPos (x i) k))
  let a := 1 / √(1+m)
  have pa : 0 ≤ a := by unfold a; positivity
  have ua : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity),one_mul]
    nlinarith [Real.sqrt_nonneg (1+m),Real.sq_sqrt (by linarith : 0 ≤ 1+m)]
  have h : atom k a ∈ cube I := by
    constructor
    · intro i;change -1 ≤ atom k a i;unfold atom;split <;> linarith
    · intro i;change atom k a i ≤ 1;unfold atom;split <;> linarith
  have e (i : D) : d i * inner (counts (x i)) (atom k a) (atom k a) =
      d i * counts (x i) k * a^2 := by
    simp [inner,atom,mul_ite,ite_mul];ring
  have b : ∑ i, d i * inner (counts (x i)) (atom k a) (atom k a) ≤ 1 := by
    simp_rw [e]
    rw [← Finset.sum_mul,hm]
    unfold a
    rw [div_pow,Real.sq_sqrt (by linarith),← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  simpa only [pointL,atom,ite_true,a] using randomLower box x (atom k 1) (atom k a) d nd hd h b
    (by simpa [pointL,atom] using pa) r nr hr lo hi (by simpa only [pointL] using cover)
#print axioms Honest.pointLower
def boundary (x : D → J → I) (k : I) (s : ℝ) :=
  Function.uncurry fun i => readout fun a y => endpoint (x i) k (decode a y) s
theorem pointUpper (x : D → J → I) (k : I) (d : D → ℝ) (nd : ∀ i, 0 ≤ d i)
    (hd : ∑ i, d i = 1) (m : ℝ) (hm : ∑ i, d i * counts (x i) k = m)
    (v : ∑ i, d i * (counts (x i) k-m)^2 ≤ m)
    (r : D → (J → Bool) → ℝ) (hr : ∀ i, ∑ u, r i u = 1)
    (g : I → ℝ) (hg : g ∈ cube I) :
    miss (experiment d x r g) (g k) (boundary x k (-1)) (boundary x k 1) ≤ 1/20 ∧
    length (experiment d x r g) (boundary x k (-1)) (boundary x k 1) ≤ 20 / √(1+m) := by
  have h := box.bound _ hg
  constructor
  · apply honestMix _ _ _ _ _ nd hd
    intro i
    exact (liftMiss (law (x i) g) (r i) (hr i) (g k)
      (fun y => endpoint (x i) k y (-1)) (fun y => endpoint (x i) k y 1)).le.trans
        (direct (binary (x i) g h) k (h k))
  · have n : 0 ≤ m := hm ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (nd i) (countPos (x i) k))
    have E := expectedRadius d (fun i => counts (x i) k) m n nd hd (fun i => countPos _ _) v
    have gap (i : D) (z : (J → Bool) × (J → Bool)) :
        max 0 (boundary x k 1 (i,z) - boundary x k (-1) (i,z)) = 2*radius (counts (x i) k) := by
      have t := countPos (x i) k
      simp only [boundary,Function.uncurry,readout,endpoint,radius]
      rw [max_eq_right (by rw [← sub_div];apply div_nonneg <;> first | positivity | linarith [Real.sqrt_nonneg (20*counts (x i) k)])]
      ring
    unfold length
    rw [Fintype.sum_prod_type]
    have eq (i : D) : (∑ z, experiment d x r g (i,z) *
        max 0 (boundary x k 1 (i,z) - boundary x k (-1) (i,z))) =
        2*(d i*radius (counts (x i) k)) := by
      simp only [gap,experiment,mixture,← Finset.sum_mul,← Finset.mul_sum,
        mass _ _ (valid (x i) _ h).2 (hr i)]
      ring
    simp_rw [eq]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ) ≤ 2)).trans (by rw [← mul_div_assoc];norm_num)
#print axioms Honest.pointUpper
