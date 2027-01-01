import Fixed337
import Mathlib.Data.Fintype.EquivFin
namespace Honest
open Real
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def sign (b : Bool) : ℝ := if b then 1 else -1
def coin (a : ℝ) (b : Bool) := (1+sign b*a)/2
def law (x : J → I) (g : I → ℝ) (z : J → Bool) := ∏ j, coin (g (x j)) (z j)
def shift (f : I → ℝ) := fun i => f i/4
def opp (f : I → ℝ) := fun i => -(f i/4)
omit [Fintype I] [DecidableEq I] in
lemma valid (x : J → I) (g : I → ℝ) (h : ∀ i, |g i| ≤ 1) :
    (∀ z, 0 ≤ law x g z) ∧ (∑ z, law x g z) = 1 := by
  constructor
  · intro z
    apply Finset.prod_nonneg
    intro i _
    obtain ⟨a,b⟩ := abs_le.mp (h (x i))
    unfold coin sign;split <;> linarith
  · have a (i : J) : ∑ b, coin (g (x i)) b = 1 := by simp [coin,sign];ring
    simpa only [law,a,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : J => Bool) (fun i => coin (g (x i)))).symm
lemma affinity (x : J → I) (f : I → ℝ) (h : ∀ i, |f i| ≤ 1)
    (e : inner (counts x) f f ≤ 1) :
    15/16 ≤ ∑ z, √(law x (shift f) z)*√(law x (opp f) z) := by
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
  rw [collapse] at e
  exact le_trans (by linarith) (bound Finset.univ)
end
end Honest
#print axioms Honest.affinity
