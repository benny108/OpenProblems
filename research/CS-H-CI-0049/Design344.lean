import Random343
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Honest
open Real
noncomputable section
variable {D Z : Type} [Fintype D] [Fintype Z]
def mixture (d : D → ℝ) (p : D → Z → ℝ) (o : D × Z) := d o.1 * p o.1 o.2
lemma totalMix (d : D → ℝ) (p : D → Z → ℝ) (hd : ∑ i, d i = 1) (hp : ∀ i, ∑ z, p i z = 1) :
    ∑ o, mixture d p o = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mixture,← Finset.mul_sum,hp,mul_one,hd]
lemma honestMix (d : D → ℝ) (p l u : D → Z → ℝ) (a : ℝ)
    (nd : ∀ i, 0 ≤ d i) (hd : ∑ i, d i = 1)
    (h : ∀ i, miss (p i) a (l i) (u i) ≤ 1/20) :
    miss (mixture d p) a (Function.uncurry l) (Function.uncurry u) ≤ 1/20 := by
  unfold miss
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, d i * (1/20) := by
      apply Finset.sum_le_sum
      intro i _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (nd i))
      simp only [miss,Finset.mul_sum,Function.uncurry,mixture,mul_ite,mul_zero]; exact le_rfl
    _ = _ := by rw [← Finset.sum_mul,hd,one_mul]
lemma overlapMix (d : D → ℝ) (p q : D → Z → ℝ) (e : D → ℝ)
    (nd : ∀ i, 0 ≤ d i) (hd : ∑ i, d i = 1) (he : ∑ i, d i * e i ≤ 1)
    (h : ∀ i, 1-e i/16 ≤ ∑ z, √(p i z)*√(q i z)) :
    15/16 ≤ ∑ o, √(mixture d p o)*√(mixture d q o) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, d i * (1-e i/16) := by
      simp_rw [mul_sub,mul_one,← mul_div_assoc,div_eq_mul_inv]
      rw [Finset.sum_sub_distrib,hd,← Finset.sum_mul]
      linarith
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      refine le_trans (mul_le_mul_of_nonneg_left (h i) (nd i)) ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      simp only [mixture,Real.sqrt_mul (nd i)]
      rw [mul_mul_mul_comm (√(d i)),Real.mul_self_sqrt (nd i)]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma energyAffinity (x : J → I) (f : I → ℝ) (h : ∀ i, |f i| ≤ 1)
    :
    1-inner (counts x) f f/16 ≤ ∑ z, √(law x (shift f) z)*√(law x (opp f) z) := by
  have aux (g : I → ℝ) (b : ∀ i, |g i| ≤ 1) (z : J → Bool) :
      √(law x g z) = ∏ j, √(coin (g (x j)) (z j)) := by
    unfold law;rw [Real.sqrt_prod]
    intro j _
    obtain ⟨a,c⟩ := abs_le.mp (b (x j))
    unfold coin sign;split <;> linarith
  have hp (i : I) : |shift f i| ≤ 1 := by unfold shift;rw [abs_div];norm_num;linarith [h i]
  have hm (i : I) : |opp f i| ≤ 1 := by rw [opp,abs_neg];exact hp i
  simp only [aux _ hp,aux _ hm,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : J => Bool)
    (fun i b => √(coin (shift f (x i)) b)*√(coin (opp f (x i)) b))]
  let u := fun j => ∑ b, √(coin (shift f (x j)) b)*√(coin (opp f (x j)) b)
  have k (j : J) : 1-f (x j)*f (x j)/16 ≤ u j ∧ u j ≤ 1 := by
    let a := (1+f (x j)/4)/2
    let b := (1-f (x j)/4)/2
    obtain ⟨l,r⟩ := abs_le.mp (h (x j))
    have p : 0 ≤ a := by unfold a;linarith
    have q : 0 ≤ b := by unfold b;linarith
    have v : u j = 2*(√a*√b) := by
      simp [u,coin,sign,shift,opp,a,b,sub_eq_add_neg];ring
    have sq : (u j)^2 = 1-f (x j)*f (x j)/16 := by
      rw [v,mul_pow,mul_pow,sq_sqrt p,sq_sqrt q];unfold a b;ring
    have a1 : 0 ≤ u j := by rw [v];positivity
    have a2 : u j ≤ 1 := by nlinarith [sq_nonneg (f (x j))]
    constructor <;> nlinarith
  classical
  have bound (s : Finset J) : 1-(∑ j ∈ s, f (x j)*f (x j))/16 ≤ ∏ j ∈ s, u j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi]
      have l : 0 ≤ u i := by unfold u;apply Finset.sum_nonneg;intro j _;positivity
      have r : 0 ≤ ∑ j ∈ s, f (x j)*f (x j) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      linarith [mul_le_mul_of_nonneg_left ih l,mul_le_mul_of_nonneg_right (k i).2 r,(k i).1]
  rw [collapse]; exact bound Finset.univ
def experiment (d : D → ℝ) (x : D → J → I) (r : D → (J → Bool) → ℝ) (g : I → ℝ) :=
  mixture d (fun i => joint (law (x i) g) (r i))
theorem randomLower {K : Set (I → ℝ)} (C : Class K) (x : D → J → I) (w f : I → ℝ)
    (d : D → ℝ) (nd : ∀ i, 0 ≤ d i) (hd : ∑ i, d i = 1)
    (hf : f ∈ K) (e : ∑ i, d i * inner (counts (x i)) f f ≤ 1) (a : 0 ≤ L w f)
    (r : D → (J → Bool) → ℝ) (nr : ∀ i u, 0 ≤ r i u) (hr : ∀ i, ∑ u, r i u = 1)
    (lo hi : D × ((J → Bool) × (J → Bool)) → ℝ)
    (cover : ∀ g ∈ K, miss (experiment d x r g) (L w g) lo hi ≤ 1/20) :
    ∃ g ∈ K, L w f / 6 ≤ length (experiment d x r g) lo hi := by
  have s : shift f ∈ K := by
    convert C.segment _ C.zero f hf (1/4) (by norm_num) (by norm_num) using 1
    funext i
    simp [shift,mix]; ring
  have o : opp f ∈ K := C.symm _ s
  refine ⟨_,s,?_⟩
  have gap : L w (shift f) - L w (opp f) = L w f / 2 := by
    unfold L
    rw [← Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold shift opp
    ring
  have ok (g : I → ℝ) (hg : g ∈ K) :
      (∀ z, 0 ≤ experiment d x r g z) ∧ ∑ z, experiment d x r g z = 1 := by
    have b (i : D) := valid (x i) g (C.bound _ hg)
    exact ⟨fun z => mul_nonneg (nd _) (mul_nonneg ((b _).1 _) (nr _ _)),
      totalMix _ _ hd (fun i => mass _ _ (b i).2 (hr i))⟩
  have H : 15/16 ≤ ∑ z, √(experiment d x r (shift f) z)*√(experiment d x r (opp f) z) := by
    apply overlapMix _ _ _ _ nd hd e
    intro i
    rw [preserve _ _ _ (valid (x i) _ (C.bound _ s)).1 (valid (x i) _ (C.bound _ o)).1 (nr i) (hr i)]
    exact energyAffinity _ _ (C.bound _ hf)
  have t := width _ _ lo hi _ _ (by rw [gap]; linarith) (ok _ s).1 (ok _ o).1
    (ok _ s).2 (ok _ o).2 H (cover _ s) (cover _ o)
  rw [gap,div_div] at t
  norm_num at t
  exact t
#print axioms Honest.randomLower
#print axioms Honest.honestMix
theorem adaptive {K : Set (I → ℝ)} (C : Class K) (x : D → J → I) (w : I → ℝ) :
    ∃ f : D → I → ℝ, (∀ i, f i ∈ K ∧ inner (counts (x i)) (f i) (f i) ≤ 1) ∧
    let R := fun i => ratio w (counts (x i)) (f i)
    (∀ i, 0 ≤ R i) ∧
    ∀ g ∈ K, ∀ d : D → ℝ, (∀ i, 0 ≤ d i) → (∑ i, d i = 1) →
      ∀ r : D → (J → Bool) → ℝ, (∀ i, ∑ u, r i u = 1) →
      miss (experiment d x r g) (L w g)
        (Function.uncurry fun i => readout fun a y => center (x i) (f i) (R i) (decode a y)-11*R i)
        (Function.uncurry fun i => readout fun a y => center (x i) (f i) (R i) (decode a y)+11*R i)
        ≤ 1/20 := by
  have h := fun i => observedUpper C (x i) w
  let f := fun i => Classical.choose (h i)
  have b := fun i => Classical.choose_spec (h i)
  refine ⟨f,fun i => ⟨(b i).1,(b i).2.1⟩,fun i => (b i).2.2.1,?_⟩
  intro g hg d nd hd r hr
  apply honestMix _ _ _ _ _ nd hd
  exact fun i => (b i).2.2.2.2 g hg (r i) (hr i)
#print axioms Honest.adaptive
