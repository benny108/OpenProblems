import Design344
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Honest
noncomputable section
variable {Ω : Type} [Fintype Ω]
theorem commonMass (p q m l u : Ω → ℝ) (a b : ℝ) (ab : b ≤ a)
    (nm : ∀ z, 0 ≤ m z) (mp : ∀ z, m z ≤ p z) (mq : ∀ z, m z ≤ q z)
    (hp : miss p a l u ≤ 1/20) (hq : miss q b l u ≤ 1/20) :
    (a-b)*((∑ z, m z)-1/10) ≤ length p l u := by
  have aux (z : Ω) : (a-b)*(m z - (if a ∈ Set.Icc (l z) (u z) then 0 else p z)
      - (if b ∈ Set.Icc (l z) (u z) then 0 else q z)) ≤ p z * max 0 (u z-l z) := by
    have t := (nm z).trans (mp z)
    have n := mul_nonneg t (le_max_left (0:ℝ) (u z-l z))
    split
    · rename_i ha
      split
      · rename_i hb
        rw [sub_zero,sub_zero,mul_comm]
        exact mul_le_mul (mp z) (le_trans (by linarith [ha.2,hb.1]) (le_max_right _ _)) (sub_nonneg.mpr ab) t
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ab) (by linarith [mq z])) n
    · split <;> exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ab)
        (by linarith [mp z,mq z,nm z])) n
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => aux z)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at h
  unfold miss at hp hq
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ab)) h
variable {D I J : Type} [Fintype D] [Fintype J] [DecidableEq J]
def absent (x : J → I) (k : I) := ∀ j, x j ≠ k
open Classical in
def missing (x : D → J → I) (d : D → ℝ) (k : I) :=
  ∑ i, if absent (x i) k then d i else 0
theorem unseen (x : D → J → I) (d : D → ℝ) (nd : ∀ i, 0 ≤ d i)
    (k : I) (f g : I → ℝ) (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (eq : ∀ i, i ≠ k → f i = g i) (ab : g k ≤ f k)
    (r : D → (J → Bool) → ℝ) (nr : ∀ i u, 0 ≤ r i u) (hr : ∀ i, ∑ u, r i u = 1)
    (l u : D × ((J → Bool) × (J → Bool)) → ℝ)
    (hp : miss (experiment d x r f) (f k) l u ≤ 1/20)
    (hq : miss (experiment d x r g) (g k) l u ≤ 1/20) :
    (f k-g k)*(missing x d k-1/10) ≤ length (experiment d x r f) l u := by
  classical
  let m := mixture (fun i => if absent (x i) k then d i else 0) (fun i => joint (law (x i) f) (r i))
  have total : ∑ z, m z = missing x d k := by
    rw [Fintype.sum_prod_type]
    unfold missing
    apply Finset.sum_congr rfl
    intro i _
    simp only [m,mixture,← Finset.mul_sum,mass _ _ (valid (x i) _ hf).2 (hr i),mul_one]
  rw [← total]
  have pos (v : I → ℝ) (hv : ∀ i, |v i| ≤ 1) (i : D) (z : (J → Bool) × (J → Bool)) :
      0 ≤ joint (law (x i) v) (r i) z := mul_nonneg ((valid _ _ hv).1 _) (nr _ _)
  refine commonMass _ _ m _ _ _ _ ab ?_ ?_ ?_ hp hq
  · intro z
    exact mul_nonneg (by dsimp only; split;exact nd _;exact le_rfl) (pos f hf _ _)
  · intro z
    exact mul_le_mul_of_nonneg_right (by dsimp only; split;exact le_rfl;exact nd _) (pos f hf _ _)
  · rintro ⟨i,z⟩
    simp only [m,experiment,mixture]
    split
    · rename_i h
      have E : law (x i) f = law (x i) g := by
        funext y
        unfold law
        apply Finset.prod_congr rfl
        intro j _
        rw [eq _ (h j)]
      rw [E]
    · rw [zero_mul];exact mul_nonneg (nd _) (pos g hg _ _)
#print axioms Honest.unseen
theorem iidMissing [Fintype I] (p : I → ℝ) (hp : ∑ i, p i = 1) (k : I) :
    missing (fun x : J → I => x) (fun x => ∏ j, p (x j)) k =
    (1-p k)^Fintype.card J := by
  classical
  let v := fun i => if i = k then (0:ℝ) else p i
  have s : ∑ i, v i = 1-p k := by
    have h (i : I) : v i = p i - (if i = k then p k else 0) := by
      unfold v;split <;> simp_all
    simp_rw [h,Finset.sum_sub_distrib,hp]
    simp
  have t (x : J → I) : (if absent x k then ∏ j, p (x j) else 0) = ∏ j, v (x j) := by
    split
    · rename_i h
      apply Finset.prod_congr rfl
      intro j _
      simp [v,h j]
    · rename_i h
      unfold absent at h
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [v,hj])).symm
  unfold missing
  simp_rw [t]
  rw [← Fintype.prod_sum (κ:=fun _ : J => I) (fun _ => v)]
  simp [s]
theorem cluster (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (r : Bool → (J → Bool) → ℝ) (nr : ∀ i u, 0 ≤ r i u) (hr : ∀ i, ∑ u, r i u = 1)
    (l u : Bool × ((J → Bool) × (J → Bool)) → ℝ)
    (cover : ∀ f : Bool → ℝ, (∀ i, |f i| ≤ 1) →
      miss (experiment (fun _ => 1/2) (fun i _ => i) r f) (f true) l u ≤ 1/20) :
    ∃ f : Bool → ℝ, (∀ i, |f i| ≤ 1) ∧
      4/5 ≤ length (experiment (fun _ => 1/2) (fun i _ => i) r f) l u := by
  let f := fun i : Bool => if i then (1:ℝ) else 0
  let g := fun i : Bool => -f i
  have hf (i) : |f i| ≤ 1 := by cases i <;> norm_num [f]
  have hg (i) : |g i| ≤ 1 := by simpa [g] using hf i
  refine ⟨f,hf,?_⟩
  have t := unseen (fun i (_ : J) => i) (fun _ => 1/2) (by intro;norm_num) true f g hf hg
    (by intro i hi; cases i <;> simp_all [g,f]) (by norm_num [g,f]) r nr hr l u (cover f hf) (cover g hg)
  norm_num [missing,absent,f,g] at t
  exact t
#print axioms Honest.cluster
#print axioms Honest.iidMissing
