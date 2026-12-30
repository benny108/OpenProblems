import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Clip
open Real
noncomputable section
variable {X : Type} [Fintype X]
def err (p g : X → ℝ) (x : ℝ) := ∑ i, p i * (g i-x)^2
def affinity (p q : X → ℝ) := ∑ i, √(p i) * √(q i)
lemma two (p q g : X → ℝ) (x y : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (h : 3/4 ≤ affinity p q) :
    (y-x)^2/8 ≤ max (err p g x) (err q g y) := by
  have k (i : X) :
      (4*(√(p i)*√(q i)) - (p i+q i))*(y-x)^2 ≤
        4*(p i*(g i-x)^2 + q i*(g i-y)^2) := by
    have a := sq_nonneg (2*√(p i)*(g i-x)-√(q i)*(y-x))
    have b := sq_nonneg (2*√(q i)*(y-g i)-√(p i)*(y-x))
    simp only [sub_sq,mul_pow,sq_sqrt (hp i),sq_sqrt (hq i)] at a b
    linarith
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ => k i
  simp only [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,sp,sq] at b
  unfold affinity at h
  apply le_trans _ (show (err p g x + err q g y)/2 ≤ max (err p g x) (err q g y) from by
    linarith [le_max_left (err p g x) (err q g y),le_max_right (err p g x) (err q g y)])
  unfold err
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (y-x))]
lemma cell (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (h : (a-b)^2 ≤ c*a) :
    a+b-2*√a*√b ≤ c := by
  have h1 : (√a-√b)^2 * (√a+√b)^2 = (a-b)^2 := by
    rw [← mul_pow,mul_comm,← sq_sub_sq,sq_sqrt ha.le,sq_sqrt hb]
  have h2 : a ≤ (√a+√b)^2 := by
    nlinarith [sq_sqrt ha.le,sqrt_nonneg a,sqrt_nonneg b]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (√a-√b))
  have h4 := le_of_mul_le_mul_right (h3.trans (h1.le.trans h)) ha
  nlinarith [sq_sqrt ha.le,sq_sqrt hb]
end
end Clip
-- Bin Huang, ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace RD
noncomputable section
open Real Clip
abbrev Cell := Bool × Bool
def row (d u : ℝ) (c : Cell) :=
  if c.1 then d * (if c.2 then 1/2+u else 1/2-u) else (1-d)/2
lemma pos {d u : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) (l : 0 ≤ u) (r : u ≤ 1/4)
    (c : Cell) : 0 ≤ row d u c := by
  unfold row
  split
  · apply mul_nonneg hd;split <;> linarith
  · linarith
lemma total (d u : ℝ) : ∑ c, row d u c = 1 := by
  simp [row,Fintype.sum_prod_type];ring
lemma close {d u : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) (l : 0 ≤ u) (r : u ≤ 1/4) :
    1-2*d*u^2 ≤ affinity (row d 0) (row d u) := by
  have a := cell (1/2) (1/2+u) (2*u^2) (by norm_num) (by linarith) (by nlinarith)
  have b := cell (1/2) (1/2-u) (2*u^2) (by norm_num) (by linarith) (by nlinarith)
  have z : 1-2*u^2 ≤ √(1/2)*√(1/2+u)+√(1/2)*√(1/2-u) := by linarith
  simp only [affinity,Fintype.sum_prod_type,Fintype.sum_bool,row,ite_true,Bool.false_eq_true,
    ite_false,add_zero,sub_zero,Real.sqrt_mul hd,Real.mul_self_sqrt (show 0 ≤ (1-d)/2 by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left z hd,Real.mul_self_sqrt hd,
    congrArg (fun v => v*(√(1/2)*√(1/2+u)+√(1/2)*√(1/2-u))) (Real.mul_self_sqrt hd)]
variable {n : ℕ}
def joint (p : Fin n → Cell → ℝ) (x : Fin n → Cell) := ∏ i, p i (x i)
lemma tensor (p q : Fin n → Cell → ℝ) (hp : ∀ i x, 0 ≤ p i x) (hq : ∀ i x, 0 ≤ q i x) :
    affinity (joint p) (joint q) = ∏ i, affinity (p i) (q i) := by
  have aux (a : Fin n → Cell → ℝ) (h : ∀ i x, 0 ≤ a i x) (x : Fin n → Cell) :
      √(joint a x) = ∏ i, √(a i (x i)) := by
    unfold joint
    rw [Real.sqrt_prod]
    exact fun i _ => h _ _
  unfold affinity
  simp only [aux p hp,aux q hq,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ : Fin n => Cell) (fun i x => √(p i x)*√(q i x))).symm
lemma product (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, 1-b i ≤ a i) (s : Finset (Fin n)) :
    1 - ∑ i ∈ s, b i ≤ ∏ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have k := Finset.sum_nonneg (s:=s) (fun j _ => hb j)
    by_cases e : 0 ≤ 1-∑ j ∈ s, b j
    · nlinarith [mul_le_mul (h i) ih e (ha i),mul_nonneg (hb i) k]
    · nlinarith [hb i,mul_nonneg (ha i) (Finset.prod_nonneg (s:=s) (fun j _ => ha j))]
end
end RD
namespace RD
noncomputable section
def smooth (f : ℝ → ℝ) :=
  (∀ x, 0 ≤ x → 0 ≤ f x ∧ f x ≤ 1/4) ∧
  ∃ slope : ℝ → ℝ, ∀ x y, 0 ≤ x → 0 ≤ y →
    |f y - f x - slope x * (y-x)| ≤ (y-x)^2/4
def bump (h x : ℝ) := (max (h-x) 0)^2/4
lemma regular (h : ℝ) (hu : h ≤ 1) : smooth (bump h) := by
  constructor
  · intro x hx
    unfold bump
    rw [max_def]
    split <;> constructor <;> nlinarith
  · refine ⟨fun x => -(max (h-x) 0)/2,?_⟩
    intro x y _ _
    unfold bump
    dsimp only
    rw [abs_le,max_def,max_def]
    split <;> split <;> constructor <;> nlinarith [sq_nonneg (y-x),sq_nonneg (h-y),sq_nonneg (h-x)]
def takeup (d x : ℝ) := if x < 0 then 0 else d
def shift (f : ℝ → ℝ) (x : ℝ) := if x < 0 then 0 else f x
variable {n : ℕ}
def localCount (X : Fin n → ℝ) (h : ℝ) : ℝ :=
  ∑ i, if 0 ≤ X i ∧ X i < h then (1:ℝ) else 0
lemma energy (X : Fin n → ℝ) (h d : ℝ) (_hd : 0 ≤ d) (du : d ≤ 1) :
    ∑ i, 2 * takeup d (X i) * (shift (bump h) (X i))^2 ≤ localCount X h * (h^4/8) := by
  unfold localCount
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  unfold takeup shift bump
  by_cases a : X i < 0
  · simp [a,not_le.mpr a]
  by_cases b : X i < h
  · simp only [a,ite_false,le_of_not_gt a,b,and_self,ite_true,one_mul,
      max_eq_left (sub_nonneg.mpr b.le)]
    have p := pow_le_pow_left₀ (sub_nonneg.mpr b.le) (show h-X i ≤ h by linarith) 4
    nlinarith [mul_le_of_le_one_left (by positivity : 0 ≤ (h-X i)^4) du]
  · simp [a,b,max_eq_right (sub_nonpos.mpr (le_of_not_gt b))]
end
end RD
namespace RD
open Clip Real
noncomputable section
variable {n : ℕ}
def sample (X : Fin n → ℝ) (d : ℝ) (f : ℝ → ℝ) :=
  joint (fun i => row (takeup d (X i)) (shift f (X i)))
theorem lower (X : Fin n → ℝ) (d h : ℝ) (hd : 0 < d) (du : d ≤ 1)
    (hp : 0 < h) (hu : h ≤ 1) (budget : localCount X h * h^4 ≤ 2)
    (g : (Fin n → Cell) → ℝ) :
    ∃ f, smooth f ∧ h^4/128 ≤ err (sample X d f) g (f 0) := by
  let a := fun i => takeup d (X i)
  let u := fun i => shift (bump h) (X i)
  have ha (i) : 0 ≤ a i ∧ a i ≤ 1 := by unfold a takeup;split <;> constructor <;> linarith
  have hb (i) : 0 ≤ u i ∧ u i ≤ 1/4 := by
    unfold u shift
    split
    · norm_num
    · exact (regular h hu).1 _ (by linarith)
  let p := fun i => row (a i) 0
  let q := fun i => row (a i) (u i)
  have pp (i) := pos (ha i).1 (ha i).2 (le_refl (0:ℝ)) (by norm_num)
  have qq (i) := pos (ha i).1 (ha i).2 (hb i).1 (hb i).2
  have z : 3/4 ≤ affinity (joint p) (joint q) := by
    rw [tensor p q pp qq]
    apply le_trans _ (product (fun i => affinity (p i) (q i)) (fun i => 2*a i*(u i)^2)
      (fun i => Finset.sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (fun i => mul_nonneg (by linarith [(ha i).1]) (sq_nonneg _))
      (fun i => close (ha i).1 (ha i).2 (hb i).1 (hb i).2) Finset.univ)
    unfold a u
    linarith [energy X h d hd.le du]
  have norm (v : Fin n → ℝ) : ∑ x, joint (fun i => row (a i) (v i)) x = 1 := by
    simpa only [joint,total,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Cell) (fun i => row (a i) (v i))).symm
  have k := two _ _ g 0 (bump h 0) (fun x => Finset.prod_nonneg fun i _ => pp i (x i))
    (fun x => Finset.prod_nonneg fun i _ => qq i (x i)) (norm (fun _ => 0)) (norm u) z
  rw [show (bump h 0-0)^2/8 = h^4/128 by simp [bump,max_eq_left hp.le];ring] at k
  rcases le_max_iff.mp k with l|r
  · refine ⟨fun _ => 0,⟨fun _ _ => by norm_num,⟨fun _ => 0,fun x y _ _ => by simp;positivity⟩⟩,?_⟩
    have eq : sample X d (fun _ => 0) = joint p := by simp [sample,shift,p,a]
    rw [eq];exact l
  · exact ⟨bump h,regular h hu,r⟩
end
end RD
namespace RD
open Real
theorem rate {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) (d : ℝ) (hd : 0 < d) (du : d ≤ 1)
    (design : let h := (n:ℝ)^(-1/5:ℝ); localCount X h ≤ 2*n*h)
    (g : (Fin n → Cell) → ℝ) :
    ∃ f, smooth f ∧ (n:ℝ)^(-4/5:ℝ)/128 ≤ Clip.err (sample X d f) g (f 0) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  let h := (n:ℝ)^(-1/5:ℝ)
  have hp : 0 < h := by unfold h; positivity
  have hu : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have five : (n:ℝ)*h^5 = 1 := by
    unfold h
    rw [← Real.rpow_mul_natCast np.le,show (-1/5:ℝ)*(↑(5:ℕ)) = -1 by norm_num,
      Real.rpow_neg_one,mul_inv_cancel₀ np.ne']
  change localCount X h ≤ 2*n*h at design
  have k : localCount X h * h^4 ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right design (show 0 ≤ h^4 by positivity)]
  have eq : h^4 = (n:ℝ)^(-4/5:ℝ) := by
    unfold h
    rw [← Real.rpow_mul_natCast np.le];norm_num
  rw [← eq]
  exact lower X d h hd du hp hu k g
end RD
namespace RD
open Filter Topology
noncomputable section
def kernel (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := row (takeup d x) (shift f x)
def meanY (K : ℝ → Cell → ℝ) (x : ℝ) := K x (true,true) + K x (false,true)
def meanD (K : ℝ → Cell → ℝ) (x : ℝ) := K x (true,true) + K x (true,false)
def sides (m : ℝ → ℝ) (l r : ℝ) :=
  Tendsto m (𝓝[<] 0) (𝓝 l) ∧ Tendsto m (𝓝[>] 0) (𝓝 r)
lemma right {f : ℝ → ℝ} (hf : smooth f) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  obtain ⟨s,h⟩ := hf.2
  let a := fun x => f 0 + s 0 * x - x^2/4
  let b := fun x => f 0 + s 0 * x + x^2/4
  have ha : Continuous a := by unfold a;fun_prop
  have hb : Continuous b := by unfold b;fun_prop
  have lo : Tendsto a (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa [a] using (ha.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  have hi : Tendsto b (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa [b] using (hb.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [self_mem_nhdsWithin] with x hx
    unfold a
    linarith [(abs_le.mp (h 0 x le_rfl (le_of_lt hx))).1]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    unfold b
    linarith [(abs_le.mp (h 0 x le_rfl (le_of_lt hx))).2]
theorem limits (d : ℝ) (f : ℝ → ℝ) (hf : smooth f) :
    sides (meanY (kernel d f)) (1/2) (1/2+d*f 0) ∧
    sides (meanD (kernel d f)) 0 d := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x < 0 at hx
    norm_num [meanY,kernel,takeup,row,hx]
  · apply (tendsto_const_nhds.add (tendsto_const_nhds.mul (right hf))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    simp [meanY,kernel,takeup,row,shift,not_lt.mpr hx.le];ring
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x < 0 at hx
    simp [meanD,kernel,takeup,row,hx]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    simp [meanD,kernel,takeup,row,not_lt.mpr hx.le];ring
end
end RD
namespace RD
noncomputable section
def regularSide (m : ℝ → ℝ) :=
  ∃ slope : ℝ → ℝ, ∀ x y, 0 ≤ x → 0 ≤ y →
    |m y - m x - slope x * (y-x)| ≤ (y-x)^2/4
def piece (m : ℝ → ℝ) (l r : ℝ) :=
  sides m l r ∧ regularSide m ∧ regularSide (fun x => if x = 0 then l else m (-x))
def admissible (K : ℝ → Cell → ℝ) (d t : ℝ) :=
  (∀ x c, 0 ≤ K x c) ∧ (∀ x, ∑ c, K x c = 1) ∧
  ∃ yl yr dl dr, piece (meanY K) yl yr ∧ piece (meanD K) dl dr ∧
    dr - dl = d ∧ (yr - yl)/(dr-dl) = t
lemma flat (m : ℝ → ℝ) (z : ℝ) (e : ∀ x, 0 ≤ x → m x = z) : regularSide m := by
  refine ⟨fun _ => 0,fun x y hx hy => ?_⟩
  simp [e x hx,e y hy];positivity
theorem valid (d : ℝ) (hd : 0 < d) (du : d ≤ 1) (f : ℝ → ℝ) (hf : smooth f) :
    admissible (kernel d f) d (f 0) := by
  obtain ⟨ly,ld⟩ := limits d f hf
  refine ⟨?_,fun _ => total _ _,1/2,1/2+d*f 0,0,d,⟨ly,?_,?_⟩,
    ⟨ld,?_,?_⟩,by ring,by field_simp;ring⟩
  · intro x c
    unfold kernel takeup shift
    split
    · exact pos le_rfl (by norm_num) le_rfl (by norm_num) c
    · exact pos hd.le du (hf.1 x (by linarith)).1 (hf.1 x (by linarith)).2 c
  · obtain ⟨s,h⟩ := hf.2
    refine ⟨fun x => d*s x,?_⟩
    intro x y hx hy
    have e (z : ℝ) (hz : 0 ≤ z) : meanY (kernel d f) z = 1/2+d*f z := by
      simp [meanY,kernel,row,takeup,shift,not_lt.mpr hz];ring
    rw [e x hx,e y hy]
    have a := (abs_le.mp (h x y hx hy))
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a.1 hd.le,
      mul_le_mul_of_nonneg_left a.2 hd.le,mul_nonneg (sub_nonneg.mpr du) (sq_nonneg (y-x))]
  · apply flat _ (1/2)
    intro x hx
    split
    · rfl
    · rename_i hne; norm_num [meanY,kernel,takeup,row,neg_neg_of_pos (lt_of_le_of_ne hx (Ne.symm hne))]
  · apply flat _ d
    intro x hx
    simp [meanD,kernel,row,takeup,not_lt.mpr hx];ring
  · apply flat _ 0
    intro x hx
    split
    · rfl
    · rename_i hne; simp [meanD,kernel,takeup,row,neg_neg_of_pos (lt_of_le_of_ne hx (Ne.symm hne))]
theorem minimax {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) (d : ℝ) (hd : 0 < d) (du : d ≤ 1)
    (design : let h := (n:ℝ)^(-1/5:ℝ); localCount X h ≤ 2*n*h)
    (g : (Fin n → Cell) → ℝ) :
    ∃ K t, admissible K d t ∧ (∀ x, meanD K x = takeup d x) ∧ (n:ℝ)^(-4/5:ℝ)/128 ≤
      Clip.err (joint (fun i => K (X i))) g t := by
  obtain ⟨f,hf,e⟩ := rate hn X d hd du design g
  refine ⟨_,_,valid d hd du f hf,?_,e⟩
  intro x
  simp [meanD,kernel,row];ring
end
end RD
#print axioms RD.minimax
