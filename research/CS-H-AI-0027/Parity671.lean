import Boundless.Problems.Curated.CS_H_AI_0027
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Margin
open Finset
abbrev X (n : ℕ) := Fin n → Bool
variable {n : ℕ}
def flip (i : Fin n) (x : X n) : X n := fun j => if j=i then !(x j) else x j
def OddTest (S : Finset (Fin n)) (g : X n → ℝ) :=
  ∀ i ∉ S, ∀ x, g (flip i x) = -g x
def Aff (a : X n → ℝ) := ∃ (c : ℝ) (u : Fin n → Bool → ℝ), ∀ x, a x = c + ∑ i, u i (x i)
def Low (d : ℕ) (f : X n → ℝ) :=
  ∀ S : Finset (Fin n), S.card+d < n → ∀ g, OddTest S g → ∑ x, g x * f x = 0

theorem one : Low (n:=n) 0 (fun _ => 1) := by
  intro S h g hg
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (Fin n)).card by simpa using h)
  have inv : Function.Involutive (flip i) := by
    intro x
    funext j
    by_cases e : j=i <;> simp [flip,e]
  have b := Equiv.sum_comp (inv.toPerm) g
  change (∑ x, g (flip i x)) = ∑ x, g x at b
  simp_rw [hg i hi, sum_neg_distrib] at b
  simp only [mul_one]
  linarith

theorem times {d : ℕ} {f a : X n → ℝ} (hf : Low d f) (ha : Aff a) :
    Low (d+1) (fun x => f x * a x) := by
  intro S h g hg
  obtain ⟨c,u,hu⟩ := ha
  have eq (x) : g x * (f x * a x) = c*(g x*f x) + ∑ i, g x*u i (x i)*f x := by
    rw [hu,← sum_mul,← mul_sum]
    ring
  simp_rw [eq]
  rw [sum_add_distrib,← mul_sum,hf S (by omega) g hg, mul_zero,zero_add,sum_comm]
  apply sum_eq_zero
  intro i _
  apply hf (insert i S) (by have := card_insert_le i S; omega) (fun x => g x*u i (x i))
  intro j hj x
  simp only [mem_insert,not_or] at hj
  dsimp only
  rw [hg j hj.2]
  simp [flip,Ne.symm hj.1]

theorem scale {a : X n → ℝ} (ha : Aff a) (b : ℝ) : Aff (fun x => 1-a x/b) := by
  obtain ⟨c,u,h⟩ := ha
  refine ⟨1-c/b,fun i t => -(u i t * b⁻¹),fun x => ?_⟩
  dsimp only
  rw [h,sum_neg_distrib,← sum_mul]
  ring

theorem vanish {d : ℕ} {f : X n → ℝ} (hf : Low d f) (lt : d < n)
    (χ : X n → ℝ) (odd : OddTest ∅ χ) : ∑ x, χ x * f x = 0 :=
  hf ∅ (by simpa) χ odd

theorem productLow {K : Type} (S : Finset K) (d : K → X n → ℝ)
    (hd : ∀ i, Aff (d i)) : Low S.card (fun x => ∏ i ∈ S, d i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (one (n:=n))
  | @insert i S hi ih =>
    simpa [prod_insert hi,card_insert_of_notMem hi,mul_comm] using times ih (hd i)

noncomputable def residual (d : X n → ℝ) (roots : List ℝ) (x : X n) :=
  (roots.map fun b => 1-d x/b).prod

theorem moment {m : ℕ} {w a d : X n → ℝ} (hw : Low m w) (ha : Aff a) (hd : Aff d)
    (pos : ∀ x, 0 < d x) (χ : X n → ℝ) (odd : OddTest ∅ χ)
    (roots : List ℝ) (lt : m+roots.length < n) :
    ∑ x, χ x * w x * (a x/d x) =
      ∑ x, χ x * w x * (a x/d x) * residual d roots x := by
  induction roots generalizing m w with
  | nil => simp [residual]
  | cons b bs ih =>
    simp only [List.length_cons] at lt
    have h := ih (times hw (scale hd b)) (by omega)
    have z := vanish (times hw ha) (by omega) χ odd
    calc
      _ = (∑ x, χ x * w x * (a x/d x)) - (∑ x, χ x * (w x * a x))*b⁻¹ := by rw [z];ring
      _ = ∑ x, χ x * (w x * (1-d x/b)) * (a x/d x) := by
        rw [sum_mul,← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        have ne := (pos x).ne'
        simp only [div_eq_mul_inv]
        field_simp
      _ = _ := by
        rw [h]
        apply sum_congr rfl
        intro x _
        simp only [residual,List.map_cons,List.prod_cons]
        ring

theorem bottleneck {K : Type} [Fintype K] [DecidableEq K]
    (a d : K → X n → ℝ) (ha : ∀ i, Aff (a i)) (hd : ∀ i, Aff (d i))
    (pos : ∀ i x, 0 < d i x) (χ : X n → ℝ) (odd : OddTest ∅ χ)
    (unit : ∀ x, |χ x| = 1) (S : Finset K) (sn : S.card < n)
    (roots : K → List ℝ) (lt : ∀ i ∉ S, S.card+(roots i).length < n)
    (err : K → ℝ) (bound : ∀ i ∉ S, ∀ x, |residual (d i) (roots i) x| ≤ err i) :
    ∃ x, χ x * (∑ i, a i x / d i x) ≤ ∑ i ∈ Sᶜ, |a i x / d i x| * err i := by
  let w := fun x => ∏ i ∈ S, d i x
  have wp : ∀ x, 0 < w x := fun x => prod_pos fun i _ => pos i x
  let f := fun i x => χ x * w x * (a i x / d i x)
  have cancel (i) (hi : i ∈ S) : ∑ x, f i x = 0 := by
    have h := vanish (times (productLow (S.erase i) d hd) (ha i))
      (by rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨i,hi⟩; omega) χ odd
    refine Eq.trans (sum_congr rfl ?_) h
    intro x _
    unfold f w
    rw [← mul_prod_erase S (fun j => d j x) hi]
    have := (pos i x).ne'
    field_simp
  by_contra! fail
  have strict := sum_lt_sum_of_nonempty (univ_nonempty (α:=X n))
    (fun x _ => mul_lt_mul_of_pos_left (fail x) (wp x))
  have eq : (∑ x, w x * (χ x * ∑ i, a i x / d i x)) =
      ∑ i ∈ Sᶜ, ∑ x, f i x := by
    simp_rw [← mul_assoc, mul_sum]
    rw [sum_comm,← sum_add_sum_compl S]
    simp only [mul_comm (w _) (χ _)]
    exact (congrArg (fun b => b + ∑ i ∈ Sᶜ, ∑ x, f i x)
      (sum_eq_zero cancel)).trans (zero_add _)
  rw [eq] at strict
  apply strict.not_ge
  simp_rw [mul_sum]
  rw [sum_comm (s := univ) (t := Sᶜ)]
  apply sum_le_sum
  intro i hi
  have h := mem_compl.mp hi
  unfold f
  rw [moment (productLow S d hd) (ha i) (hd i) (pos i) χ odd (roots i) (lt i h)]
  apply sum_le_sum
  intro x _
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,abs_mul,unit,one_mul,abs_of_pos (wp x),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound i h x)
    (abs_nonneg _)) (wp x).le

open Boundless.Curated.CS_H_AI_0027
noncomputable def sign (x : X n) : ℝ := ∏ i, if x i then (-1:ℝ) else 1

theorem signOdd : OddTest (n:=n) ∅ sign := by
  intro i _ x
  unfold sign
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ
    (fun j => if x j then (-1:ℝ) else 1) (mem_univ i)]
  have eq : ∏ j ∈ univ.erase i, (if flip i x j then (-1:ℝ) else 1) =
      ∏ j ∈ univ.erase i, (if x j then (-1:ℝ) else 1) := by
    apply prod_congr rfl
    intro j hj
    simp [flip,(mem_erase.mp hj).1]
  rw [eq]
  cases h : x i <;> simp [flip,h]

noncomputable def mass (u : Head n) (x : X n) : ℝ :=
  u.queryMass + ∑ i, u.mass i (x i)

theorem parity {k : ℕ} (H : Fin k → Head n) (S : Finset (Fin k)) (sn : S.card < n)
    (roots : Fin k → List ℝ) (lt : ∀ i ∉ S, S.card+(roots i).length < n)
    (err : Fin k → ℝ) (bound : ∀ i ∉ S, ∀ x, |residual (mass (H i)) (roots i) x| ≤ err i) :
    ∃ x, sign x * (∑ i, gap (H i) x) ≤ ∑ i ∈ Sᶜ, |gap (H i) x| * err i := by
  let a := fun i (x : X n) => (H i).queryMass*(H i).queryValue +
    ∑ j, (H i).mass j (x j)*(H i).value j (x j)
  apply bottleneck a (fun i => mass (H i)) _ _ _ sign signOdd _ S sn roots lt err bound
  · exact fun i => ⟨_,fun j b => (H i).mass j b*(H i).value j b,fun _ => rfl⟩
  · exact fun i => ⟨_,(H i).mass,fun _ => rfl⟩
  · exact fun i x => add_pos_of_pos_of_nonneg (H i).queryPos
      (sum_nonneg fun j _ => ((H i).tokenPos j (x j)).le)
  · intro x
    unfold sign
    rw [Finset.abs_prod]
    exact prod_eq_one fun i _ => by split <;> norm_num
end Margin
#print axioms Margin.parity
