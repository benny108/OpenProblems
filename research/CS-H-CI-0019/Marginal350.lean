import Bet349
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace StreamDR
noncomputable section
variable {S B C : Type} [Fintype B] [Fintype C]
lemma conditional (A : Adaptive S B) (x : S) (t : ℝ) :
    ∑ i, A.prob x i * score (A.q x) (A.u x) (A.v x) (A.a x i) (A.y x i) t =
    A.q x*(1-A.q x)*(A.b x-A.c x-t) := by
    let m := blend (A.q x) (A.u x) (A.v x)
    have e (i : B) : A.prob x i * score (A.q x) (A.u x) (A.v x) (A.a x i) (A.y x i) t =
        A.prob x i*(A.a x i*A.y x i) - A.prob x i*A.a x i*m -
        A.prob x i*A.y x i*A.q x + A.prob x i*(A.q x*m-A.q x*(1-A.q x)*t) := by
      unfold score m; ring
    simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,A.first,A.treatment,A.second,A.norm]
    have h := robust _ _ _ _ _ _ (A.either x)
    unfold score at h
    unfold m
    linarith
structure Population (S B C : Type) [Fintype B] [Fintype C] where
  arm : C → Adaptive S B
  mass : S → C → ℝ
  nn : ∀ x j, 0 ≤ mass x j
  norm : ∀ x, ∑ j, mass x j = 1
  rate : S → ℝ
  equalized : ∀ x j, (arm j).s x * ((arm j).q x*(1-(arm j).q x)) = rate x
def mean (P : Population S B C) (x : S) :=
  ∑ j, P.mass x j * ((P.arm j).b x - (P.arm j).c x)
def marginal (P : Population S B C) (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1)
    (target : ∀ x, mean P x = t) : Game S (C × B) where
  next := fun x i => (P.arm i.1).next x i.2
  p := fun x i => P.mass x i.1 * (P.arm i.1).prob x i.2
  z := fun x i => let A := P.arm i.1
                  A.s x * score (A.q x) (A.u x) (A.v x) (A.a x i.2) (A.y x i.2) t
  stake := fun _ => 1
  nonneg := fun x i => mul_nonneg (P.nn _ _) ((P.arm i.1).nn x i.2)
  total := by
    intro x
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,Adaptive.norm,mul_one,P.norm]
  solvent := by
    intro x i
    let A := P.arm i.1
    rw [one_mul]
    exact factor _ _ _ _ _ _ _ (A.propensity x) (A.treated x) (A.control x)
      (A.act x i.2) (A.outcome x i.2) ht (A.bet x)
  fair := by
    intro x
    rw [Fintype.sum_prod_type]
    have aux (j : C) : let A := P.arm j
                       ∑ i, P.mass x j * A.prob x i *
                         (A.s x * score (A.q x) (A.u x) (A.v x) (A.a x i) (A.y x i) t) =
                       P.rate x * (P.mass x j*(A.b x-A.c x)-P.mass x j*t) := by
      let A := P.arm j
      dsimp only
      simp_rw [mul_mul_mul_comm (P.mass x j) _ ((P.arm j).s x),← Finset.mul_sum,conditional]
      have h : A.s x * (A.q x*(1-A.q x)) = P.rate x := P.equalized x j
      rw [← h]
      ring
    simp_rw [aux,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,P.norm]
    unfold mean at target
    rw [target x];ring
theorem marginalAnytime (P : Population S B C) (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1)
    (target : ∀ x, mean P x = t) (x : S) (n : ℕ) :
    hit (marginal P t ht target) 40 n x 1 ≤ 1/40 := by
  linarith [ville (marginal P t ht target) 40 n x 1 (by norm_num)]
#print axioms StreamDR.marginalAnytime
