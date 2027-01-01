import RCT342
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Honest
open Real
noncomputable section
variable {Z A : Type} [Fintype Z] [Fintype A]
def joint (p : Z → ℝ) (r : A → ℝ) (o : Z × A) := p o.1 * r o.2
lemma mass (p : Z → ℝ) (r : A → ℝ) (hp : ∑ z, p z = 1) (hr : ∑ a, r a = 1) :
    ∑ o, joint p r o = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint, ← Finset.mul_sum,hr,mul_one,hp]
lemma preserve (p q : Z → ℝ) (r : A → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hq : ∀ z, 0 ≤ q z) (nr : ∀ a, 0 ≤ r a) (hr : ∑ a, r a = 1) :
    ∑ o, √(joint p r o)*√(joint q r o) = ∑ z, √(p z)*√(q z) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  have t (a : A) : √(joint p r (z,a))*√(joint q r (z,a)) =
      √(p z)*√(q z)*r a := by
    simp only [joint,Real.sqrt_mul (hp z),Real.sqrt_mul (hq z)]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (nr a)]
  simp_rw [t,← Finset.mul_sum,hr,mul_one]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def readout (b : (J → Bool) → (J → ℝ) → ℝ) (o : (J → Bool) × (J → Bool)) :=
  b o.2 (recorded o.1 o.2)
theorem randomized {K : Set (I → ℝ)} (C : Class K) (x : J → I) (w f : I → ℝ)
    (hf : f ∈ K) (e : inner (counts x) f f ≤ 1) (a : 0 ≤ L w f)
    (r : (J → Bool) → ℝ) (nr : ∀ u, 0 ≤ r u) (hr : ∑ u, r u = 1)
    (lo hi : (J → Bool) → (J → ℝ) → ℝ)
    (cover : ∀ g ∈ K, miss (joint (law x g) r) (L w g) (readout lo) (readout hi) ≤ 1/20) :
    ∃ g ∈ K, (∀ j, ∑ z, law x g z * (potential z j true - potential z j false) = g (x j)) ∧
      L w f / 6 ≤ length (joint (law x g) r) (readout lo) (readout hi) := by
  have s : shift f ∈ K := by
    convert C.segment _ C.zero f hf (1/4) (by norm_num) (by norm_num) using 1
    funext i
    simp [shift,mix]; ring
  have o : opp f ∈ K := C.symm _ s
  have u := binary x _ (C.bound _ s)
  have v := binary x _ (C.bound _ o)
  refine ⟨_,s,cate x _ (C.bound _ s),?_⟩
  have d : L w (shift f) - L w (opp f) = L w f / 2 := by
    unfold L
    rw [← Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold shift opp
    ring
  have H := affinity x f (C.bound _ hf) e
  rw [← preserve _ _ r u.nonneg v.nonneg nr hr] at H
  have t := width _ _ (readout lo) (readout hi) _ _ (by rw [d]; linarith)
    (fun z => mul_nonneg (u.nonneg z.1) (nr z.2))
    (fun z => mul_nonneg (v.nonneg z.1) (nr z.2))
    (mass _ _ u.total hr) (mass _ _ v.total hr) H (cover _ s) (cover _ o)
  rw [d] at t
  rw [div_div] at t
  norm_num at t
  exact t
#print axioms Honest.randomized
def decode (a : J → Bool) (y : J → ℝ) := fun j => sign (a j)*(2*y j-1)
lemma liftMiss (p r : (J → Bool) → ℝ) (hr : ∑ a, r a = 1) (t : ℝ)
    (l u : (J → ℝ) → ℝ) :
    miss (joint p r) t (readout fun a y => l (decode a y)) (readout fun a y => u (decode a y)) =
    miss p t (fun z => l (obs z)) (fun z => u (obs z)) := by
  unfold miss
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  have recov (a : J → Bool) : decode a (recorded z a) = obs z := funext (recover z a)
  simp only [readout,recov,joint]
  split <;> simp_all only [Finset.sum_const_zero,← Finset.mul_sum,mul_one]
theorem observedUpper {K : Set (I → ℝ)} (C : Class K) (x : J → I) (w : I → ℝ) :
    ∃ f ∈ K, inner (counts x) f f ≤ 1 ∧
    let R := ratio w (counts x) f
    0 ≤ R ∧ R ≤ L w f ∧
    ∀ g ∈ K, ∀ r : (J → Bool) → ℝ, (∑ a, r a = 1) →
      miss (joint (law x g) r) (L w g)
        (readout fun a y => center x f R (decode a y)-11*R)
        (readout fun a y => center x f R (decode a y)+11*R) ≤ 1/20 := by
  obtain ⟨f,hf,e,a,b,u⟩ := upper (Ω:=J → Bool) C x w
  refine ⟨f,hf,e,a,b,?_⟩
  intro g hg r hr
  exact (liftMiss (law x g) r hr (L w g)
    (fun y => center x f (ratio w (counts x) f) y-11*ratio w (counts x) f)
    (fun y => center x f (ratio w (counts x) f) y+11*ratio w (counts x) f)).le.trans
    (u g hg _ _ (binary x g (C.bound g hg)))
#print axioms Honest.observedUpper
