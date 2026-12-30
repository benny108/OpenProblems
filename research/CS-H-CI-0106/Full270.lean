import Target270
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Boundless.Curated.CS_H_CI_0106
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
-- CS-H-CI-0106. A is the set of admissible treated subsets after matching.
namespace Matched
variable {I : Type} [DecidableEq I]
def poly (A : Finset (Finset I)) (f : Finset I → ℝ) (w : I → ℝ) :=
  ∑ s ∈ A, f s * ∏ i ∈ s, w i

lemma affine (A : Finset (Finset I)) (f : Finset I → ℝ) (w : I → ℝ) (i : I) :
    ∃ b : ℝ, ∀ t : ℝ, poly A f (Function.update w i t) =
      poly A f w + b * (t - w i) := by
  refine ⟨∑ s ∈ A, if i ∈ s then f s * ∏ j ∈ s.erase i, w j else 0, ?_⟩
  intro t
  unfold poly
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have same (u : Finset I) (h : i ∉ u) :
      (∏ j ∈ u, Function.update w i t j) = ∏ j ∈ u, w j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact Function.update_of_ne (show j ≠ i from fun e => h (e ▸ hj)) _ _
  by_cases h : i ∈ s
  · rw [ite_eq_left h, ← Finset.prod_erase_mul s (Function.update w i t) h,
      ← Finset.prod_erase_mul s w h, same _ (Finset.notMem_erase _ _), Function.update_self]
    ring
  · rw [ite_eq_right h, same s h]; ring

def inside (l u w : I → ℝ) := ∀ i, l i ≤ w i ∧ w i ≤ u i
lemma improve (A : Finset (Finset I)) (f : Finset I → ℝ) (l u : I → ℝ)
    (s : Finset I) (w : I → ℝ) (hw : inside l u w) :
    ∃ y, inside l u y ∧ (∀ i ∈ s, y i = l i ∨ y i = u i) ∧ poly A f w ≤ poly A f y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w, hw, by simp, le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,he,hp⟩ := ih
    obtain ⟨b,hb⟩ := affine A f y i
    obtain ⟨t,ht,hg⟩ : ∃ t, (t = l i ∨ t = u i) ∧ 0 ≤ b*(t-y i) := by
      rcases le_total 0 b with h|h
      · exact ⟨u i,Or.inr rfl,mul_nonneg h (sub_nonneg.mpr (hy i).2)⟩
      · exact ⟨l i,Or.inl rfl,mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (hy i).1)⟩
    refine ⟨Function.update y i t, ?_, ?_, ?_⟩
    · intro j
      by_cases e : j = i
      · subst j; rw [Function.update_self]; rcases ht with rfl|rfl <;> constructor <;> linarith [(hy i).1,(hy i).2]
      rw [Function.update_of_ne e]; exact hy j
    · intro j hj
      rcases Finset.mem_insert.mp hj with e|h
      · subst j; rw [Function.update_self]; exact ht
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
      exact he j h
    · rw [hb]; linarith

noncomputable def mean (A : Finset (Finset I)) (f : Finset I → ℝ) (w : I → ℝ) :=
  poly A f w / poly A (fun _ => 1) w

omit [DecidableEq I] in
lemma denom (A : Finset (Finset I)) (ha : A.Nonempty) (w : I → ℝ)
    (h : ∀ i, 0 < w i) : 0 < poly A (fun _ => 1) w :=
  Finset.sum_pos (fun _ _ => mul_pos one_pos (Finset.prod_pos fun i _ => h i)) ha

omit [DecidableEq I] in
lemma centered (A : Finset (Finset I)) (f : Finset I → ℝ) (w : I → ℝ) (t : ℝ) :
    poly A (fun s => f s - t) w = poly A f w - t * poly A (fun _ => 1) w := by
  simp only [poly,sub_mul,Finset.sum_sub_distrib,one_mul,Finset.mul_sum]

variable [Fintype I]

theorem sharp (A : Finset (Finset I)) (ha : A.Nonempty) (f : Finset I → ℝ)
    (l u : I → ℝ) (hl : ∀ i, 0 < l i) (hu : ∀ i, l i ≤ u i) :
    ∃ b : I → Bool, inside l u (corner l u b) ∧
      ∀ w, inside l u w → mean A f w ≤ mean A f (corner l u b) := by
  classical
  obtain ⟨b,_,best⟩ := Finset.exists_max_image Finset.univ
    (fun b => mean A f (corner l u b)) Finset.univ_nonempty
  refine ⟨b, ?_, ?_⟩
  · intro i
    unfold corner
    split
    · exact ⟨hu i, le_rfl⟩
    · exact ⟨le_rfl,hu i⟩
  intro w hw
  let t := mean A f w
  obtain ⟨y,hy,he,hg⟩ := improve A (fun s => f s - t) l u Finset.univ w hw
  have hd := denom A ha w (fun i => (hl i).trans_le (hw i).1)
  have dy := denom A ha y (fun i => (hl i).trans_le (hy i).1)
  rw [centered,centered] at hg
  have eq : t * poly A (fun _ => 1) w = poly A f w := div_mul_cancel₀ _ hd.ne'
  have step : mean A f w ≤ mean A f y := by
    change t ≤ _ / _
    rw [le_div_iff₀ dy]
    linarith
  let c := fun i => decide (y i = u i)
  have ec : y = corner l u c := by
    funext i
    by_cases h : y i = u i
    · simp [corner,c,h]
    · simpa [corner,c,h] using (he i (Finset.mem_univ i)).resolve_right h
  rw [ec] at step
  exact step.trans (best c (Finset.mem_univ _))
end Matched

namespace Matched
variable {I : Type} [DecidableEq I] [Fintype I]
theorem interaction (A : Finset (Finset I)) (ha : A.Nonempty)
    (f : Finset I → ℝ) (a b : I → ℝ) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    ∃ c : I → Bool, IsGreatest
      {r | ∃ h, admissible h ∧ mean A f (odds a b h) = r}
      (mean A f (corner a b c)) := by
  classical
  let l (i) := min (a i) (b i)
  let u (i) := max (a i) (b i)
  obtain ⟨d,_,best⟩ := sharp A ha f l u (fun i => lt_min (pa i) (pb i))
    (fun i => (min_le_left _ _).trans (le_max_left _ _))
  let c (i) := decide (corner l u d i = b i)
  have eq : corner a b c = corner l u d := by
    funext i
    have g : corner l u d i = a i ∨ corner l u d i = b i := by
      unfold corner
      split
      · exact max_choice _ _
      · exact min_choice _ _
    by_cases h : corner l u d i = b i
    · change (if c i then b i else a i) = _
      simp [c,h]
    · change (if c i then b i else a i) = _
      simp only [c,decide_eq_true_eq,ite_eq_right h]
      exact ((g.resolve_right h).symm)
  refine ⟨c, ?_, ?_⟩
  · refine ⟨fun i => if c i then 1 else 0, ?_, ?_⟩
    · intro i; dsimp only; split <;> simp
    · congr 1
      funext i
      cases h : c i <;> simp [odds,corner,h]
  · rintro _ ⟨h,hh,rfl⟩
    rw [eq]
    apply best
    intro i
    have h0 := (hh i).1
    have h1 := sub_nonneg.mpr (hh i).2
    unfold odds l u
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (a i) (b i)) h1,
        mul_le_mul_of_nonneg_left (min_le_right (a i) (b i)) h0]
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (a i) (b i)) h1,
        mul_le_mul_of_nonneg_left (le_max_right (a i) (b i)) h0]
end Matched
namespace Matched
variable {I : Type} [DecidableEq I] [Fintype I]

lemma factor (w : I → ℝ) (hw : ∀ i, 0 < w i) (s : Finset I) :
    assignment w s = (∏ i ∈ s, w i) / ∏ i, (1+w i) := by
  have eq (i : I) : (if i ∈ s then w i / (1+w i) else 1 - w i / (1+w i)) =
      (if i ∈ s then w i else 1) / (1+w i) := by
    split
    · rfl
    · have h : 0 < 1+w i := by linarith [hw i]
      field_simp
      ring
  unfold assignment
  simp_rw [eq]
  rw [Finset.prod_div_distrib, ← Finset.prod_filter]
  simp

theorem condition (A : Finset (Finset I)) (ha : A.Nonempty) (f : Finset I → ℝ)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    0 < (∑ s ∈ A, assignment w s) ∧ conditional A f w = mean A f w := by
  let Z := ∏ i, (1+w i)
  have hz : 0 < Z := Finset.prod_pos fun i _ => add_pos one_pos (hw i)
  have eq (g : Finset I → ℝ) :
      ∑ s ∈ A, g s * assignment w s = poly A g w / Z := by
    simp only [factor w hw,poly,Z,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  have den : ∑ s ∈ A, assignment w s = poly A (fun _ => 1) w / Z := by
    simpa only [one_mul] using eq (fun _ => 1)
  constructor
  · rw [den]; exact div_pos (denom A ha w hw) hz
  · rw [conditional,eq,den,div_div_div_cancel_right₀ hz.ne']; rfl

omit [DecidableEq I] [Fintype I] in
lemma positive (a b h : I → ℝ) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i)
    (hh : admissible h) (i : I) : 0 < odds a b h i := by
  unfold odds
  rcases (hh i).1.eq_or_lt with e|e
  · simpa [← e] using pa i
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hh i).2)
      (pa i).le) (mul_pos e (pb i))

theorem conditionalSharp (A : Finset (Finset I)) (ha : A.Nonempty)
    (f : Finset I → ℝ) (a b : I → ℝ) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    ∃ c : I → Bool, IsGreatest
      {r | ∃ h, admissible h ∧ conditional A f (odds a b h) = r}
      (conditional A f (corner a b c)) := by
  obtain ⟨c,⟨h,hh,eq⟩,opt⟩ := interaction A ha f a b pa pb
  have pc (i) : 0 < corner a b c i := by unfold corner; split; exact pb i; exact pa i
  refine ⟨c,?_⟩
  rw [(condition A ha f _ pc).2]
  constructor
  · exact ⟨h,hh,(condition A ha f _ (positive a b h pa pb hh)).2.trans eq⟩
  · rintro _ ⟨g,hg,rfl⟩
    rw [(condition A ha f _ (positive a b g pa pb hg)).2]
    exact opt ⟨g,hg,rfl⟩
end Matched

namespace Matched
lemma pairProb (w : Bool → ℝ) (pw : ∀ i, 0 < w i) :
    conditional pairs hit w = w true / (w true + w false) := by
  rw [(condition pairs (by simp [pairs]) hit w pw).2]
  have hn : ({true} : Finset Bool) ≠ {false} := by simp
  simp [mean,poly,pairs,hit,hn]

theorem pairSharp (a b : Bool → ℝ) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    let U := max (a true) (b true)
    let L := min (a false) (b false)
    IsGreatest {r | ∃ h, admissible h ∧ conditional pairs hit (odds a b h) = r}
      (U / (U + L)) := by
  intro U L
  have pu : 0 < U := (pa true).trans_le (le_max_left _ _)
  have pl : 0 < L := lt_min (pa false) (pb false)
  constructor
  · let h : Bool → ℝ := fun i => if i then
        (if a true ≤ b true then 1 else 0) else (if a false ≤ b false then 0 else 1)
    have hh : admissible h := by
      intro i
      cases i <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] <;> split <;> simp
    have e : odds a b h true = U := by
      by_cases g : a true ≤ b true
      · simp [odds,h,U,g]
      · simp [odds,h,U,g,max_eq_left (le_of_not_ge g)]
    have d : odds a b h false = L := by
      by_cases g : a false ≤ b false
      · simp [odds,h,L,g]
      · simp [odds,h,L,g,min_eq_right (le_of_not_ge g)]
    exact ⟨h,hh,by rw [pairProb _ (positive a b h pa pb hh),e,d]⟩
  · rintro _ ⟨h,hh,rfl⟩
    have pw := positive a b h pa pb hh
    have e : odds a b h true ≤ U := by
      unfold odds U
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left (a true) (b true))
        (sub_nonneg.mpr (hh true).2),
        mul_le_mul_of_nonneg_left (le_max_right (a true) (b true)) (hh true).1]
    have d : L ≤ odds a b h false := by
      unfold odds L
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left (a false) (b false))
        (sub_nonneg.mpr (hh false).2),
        mul_le_mul_of_nonneg_left (min_le_right (a false) (b false)) (hh false).1]
    rw [pairProb _ pw, div_le_div_iff₀ (add_pos (pw true) (pw false)) (add_pos pu pl)]
    nlinarith [mul_le_mul e d pl.le pu.le]

theorem tighter (U L G : ℝ) (hu : 0 < U) (hl : 0 < L) (hg : 1 ≤ G) :
    U / (U + L) < G / (G+1) ↔ U < G*L := by
  rw [div_lt_div_iff₀ (add_pos hu hl) (by linarith : 0 < G+1)]
  constructor <;> intro h <;> linarith
end Matched
open Matched
theorem BR.solution : Boundless.Curated.CS_H_CI_0106.OpenProblem := by
  constructor
  · intro I _ _ A ha f a b pa pb
    refine ⟨fun h hh => (condition A ha f _ (positive a b h pa pb hh)).1, ?_⟩
    obtain ⟨hi,hhi⟩ := conditionalSharp A ha f a b pa pb
    obtain ⟨lo,⟨h,hh,eq⟩,hl⟩ := conditionalSharp A ha (fun s => -f s) a b pa pb
    have neg (w : I → ℝ) :
        conditional A (fun s => -f s) w = -conditional A f w := by
      simp only [conditional,neg_mul,Finset.sum_neg_distrib,neg_div]
    refine ⟨lo,hi,⟨⟨h,hh,?_⟩,?_⟩,hhi⟩
    · rw [neg,neg] at eq
      exact neg_injective eq
    · rintro _ ⟨u,hu,rfl⟩
      have g := hl (show conditional A (fun s => -f s) (odds a b u) ∈
        {r | ∃ x, admissible x ∧ conditional A (fun s => -f s) (odds a b x) = r}
        from ⟨u,hu,rfl⟩)
      rw [neg,neg] at g
      exact neg_le_neg_iff.mp g
  · intro a b pa pb
    refine ⟨pairSharp a b pa pb,fun G hg => tighter _ _ G ?_ ?_ hg⟩
    · exact (pa true).trans_le (le_max_left _ _)
    · exact lt_min (pa false) (pb false)
#print axioms BR.solution
