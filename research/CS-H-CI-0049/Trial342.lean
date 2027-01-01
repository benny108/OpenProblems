import Length337
namespace Honest
noncomputable section
variable {I J : Type} [Fintype J] [DecidableEq J]
def obs (z : J → Bool) (i : J) := sign (z i)
lemma binary (x : J → I) (g : I → ℝ) (h : ∀ i, |g i| ≤ 1) :
    Trial x g (law x g) obs := by
  obtain ⟨hp,sp⟩ := valid x g h
  let t := fun (i : J) (b : Bool) => sign b - g (x i)
  let w := fun (i j : J) (b : Bool) => if j=i then t j b else 1
  have fac (i : J) (z : J → Bool) : ∏ j, w i j (z j) = noise x g obs z i := by
    simp [w,t,noise,obs]
  have zero (i : J) : ∑ b, coin (g (x i)) b * t i b = 0 := by
    simp [coin,t,sign]; ring
  have orth (i k : J) (ne : i ≠ k) :
      ∑ z, law x g z * (noise x g obs z i * noise x g obs z k) = 0 := by
    simp only [← fac,law,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ:=fun _ : J => Bool)
      (fun j b => coin (g (x j)) b * (w i j b * w k j b))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [w,ne] using zero i
  refine ⟨hp,sp,?_,?_,orth⟩
  · intro i
    simp only [← fac,law,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ:=fun _ : J => Bool)
      (fun j b => coin (g (x j)) b * w i j b)]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [w] using zero i
  · intro i k
    by_cases ne : i = k
    · subst k
      simp only [ite_true,← fac,law,← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (κ:=fun _ : J => Bool)
        (fun j b => coin (g (x j)) b * (w i j b * w i j b)), Finset.prod_eq_single i]
      · simp [w,t,coin,sign]; nlinarith [sq_nonneg (g (x i))]
      · intro j _ neq
        simp [w,neq,coin,sign]; ring
      · simp
    · rw [ite_eq_right ne,orth i k ne]
variable [Fintype I] [DecidableEq I]
theorem lower {K : Set (I → ℝ)} (C : Class K) (x : J → I) (w f : I → ℝ)
    (hf : f ∈ K) (e : inner (counts x) f f ≤ 1) (a : 0 ≤ L w f)
    (lo hi : (J → Bool) → ℝ)
    (cover : ∀ g ∈ K, miss (law x g) (L w g) lo hi ≤ 1/20) :
    ∃ g ∈ K, Trial x g (law x g) obs ∧ L w f / 6 ≤ length (law x g) lo hi := by
  have s : shift f ∈ K := by
    convert C.segment _ C.zero f hf (1/4) (by norm_num) (by norm_num) using 1
    funext i
    simp [shift,mix]; ring
  have o : opp f ∈ K := C.symm _ s
  have u := binary x _ (C.bound _ s)
  have v := binary x _ (C.bound _ o)
  refine ⟨_,s,u,?_⟩
  have d : L w (shift f) - L w (opp f) = L w f / 2 := by
    unfold L
    rw [← Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold shift opp
    ring
  have t := width _ _ lo hi _ _ (by rw [d]; linarith) u.nonneg v.nonneg
    u.total v.total (affinity x f (C.bound _ hf) e) (cover _ s) (cover _ o)
  rw [d] at t
  linarith
#print axioms Honest.lower
theorem sandwich {K : Set (I → ℝ)} (C : Class K) (x : J → I) (w : I → ℝ) :
    ∃ f ∈ K, ∃ R : ℝ, 0 ≤ R ∧
    (∀ g ∈ K, ∀ (p : (J → Bool) → ℝ) (Y : (J → Bool) → J → ℝ), Trial x g p Y →
      miss p (L w g) (fun z => center x f R (Y z)-11*R)
        (fun z => center x f R (Y z)+11*R) ≤ 1/20) ∧
    ∀ lo hi : (J → Bool) → ℝ,
      (∀ g ∈ K, miss (law x g) (L w g) lo hi ≤ 1/20) →
      ∃ g ∈ K, Trial x g (law x g) obs ∧ R/6 ≤ length (law x g) lo hi := by
  obtain ⟨f,hf,e,a,b,u⟩ := upper (Ω:=J → Bool) C x w
  refine ⟨f,hf,_,a,u,?_⟩
  intro lo hi h
  obtain ⟨g,hg,t,l⟩ := lower C x w f hf e (a.trans b) lo hi h
  exact ⟨g,hg,t,le_trans (by linarith : ratio w (counts x) f / 6 ≤ L w f / 6) l⟩
#print axioms Honest.sandwich
