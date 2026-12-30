import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393, assisted by OpenAI Codex.
namespace Clip
noncomputable section
def cap (t p : ℝ) := min p t / t
lemma shrink (t p x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) :
    |cap t x - cap t p| * max t p ≤ |x-p| := by
  unfold cap
  rw [← sub_div,abs_div,abs_of_pos ht,div_mul_eq_mul_div,div_le_iff₀ ht]
  rcases le_total p t with h|h
  · rw [max_eq_left h,min_eq_left h]
    apply mul_le_mul_of_nonneg_right _ ht.le
    rcases le_total x t with g|g
    · rw [min_eq_left g]
    · rw [min_eq_right g, abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr (h.trans g))]
      linarith
  · rw [max_eq_right h,min_eq_right h]
    rcases le_total x t with g|g
    · rw [min_eq_left g,abs_of_nonpos (sub_nonpos.mpr g),
        abs_of_nonpos (sub_nonpos.mpr (g.trans h))]
      nlinarith
    · rw [min_eq_right g,sub_self,abs_zero,zero_mul]
      exact mul_nonneg (abs_nonneg _) ht.le

variable {Ω : Type} [Fintype Ω]
theorem cappedRisk (μ x : Ω → ℝ) (hm : ∀ o, 0 ≤ μ o) (one : ∑ o, μ o = 1)
    (hx : ∀ o, 0 ≤ x o) (p t n : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (hn : 0 < n)
    (var : (∑ o, μ o * (x o-p)^2)*n ≤ p) :
    (∑ o, μ o * (cap t (x o)-cap t p)^2) ≤ min 1 (1/(n*t)) := by
  have unit (y : ℝ) (hy : 0 ≤ y) : 0 ≤ cap t y ∧ cap t y ≤ 1 :=
    ⟨div_nonneg (le_min hy ht.le) ht.le,(div_le_iff₀ ht).mpr (by rw [one_mul];exact min_le_right _ _)⟩
  apply le_min
  · apply le_trans _ one.le
    apply Finset.sum_le_sum
    intro o _
    apply mul_le_of_le_one_right (hm o)
    obtain ⟨a,b⟩ := unit (x o) (hx o)
    obtain ⟨c,d⟩ := unit p hp
    nlinarith [mul_nonneg (show 0 ≤ 1+(cap t (x o)-cap t p) by linarith)
      (show 0 ≤ 1-(cap t (x o)-cap t p) by linarith)]
  · let M := max t p
    have hm' : 0 < M := ht.trans_le (le_max_left _ _)
    have h : (∑ o, μ o * (cap t (x o)-cap t p)^2)*M^2 ≤ ∑ o, μ o * (x o-p)^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro o _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hm o)
      have a := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hm'.le) (shrink t p (x o) ht (hx o)) 2
      simpa only [mul_pow,sq_abs,M] using a
    rw [le_div_iff₀ (mul_pos hn ht)]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm')
    have g := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h hn.le).trans var) ht.le
    have b : p*t ≤ M^2 := by rw [sq];exact mul_le_mul (le_max_right _ _) (le_max_left _ _) ht.le hm'.le
    linarith
#print axioms cappedRisk
end
end Clip

namespace Clip
variable {Ω J : Type} [Fintype Ω] [Fintype J]
theorem combine (μ : Ω → ℝ) (hm : ∀ o, 0 ≤ μ o) (d : J → ℝ) (e : J → Ω → ℝ)
    (B : ℝ) (h : ∀ j, ∑ o, μ o * (e j o)^2 ≤ B) :
    ∑ o, μ o * (∑ j, d j * e j o)^2 ≤ (∑ j, |d j|)^2 * B := by
  have cross (i j : J) : ∑ o, μ o * ((d i * e i o) * (d j * e j o)) ≤
      |d i| * |d j| * B := by
    let C := |d i| * |d j|
    have hc : 0 ≤ C := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc
      _ ≤ ∑ o, μ o * (C * ((e i o)^2 + (e j o)^2)/2) := by
        apply Finset.sum_le_sum
        intro o _
        apply mul_le_mul_of_nonneg_left _ (hm o)
        apply le_trans (le_abs_self _)
        simp only [abs_mul]
        have g := mul_le_mul_of_nonneg_left (sq_nonneg (|e i o| - |e j o|)) hc
        rw [sub_sq,sq_abs,sq_abs] at g
        unfold C at *
        linarith
      _ = C * ((∑ o, μ o * (e i o)^2) + ∑ o, μ o * (e j o)^2) / 2 := by
        rw [← Finset.sum_add_distrib,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intros
        ring
      _ ≤ _ := by
        change _ ≤ C * B
        linarith [mul_le_mul_of_nonneg_left (add_le_add (h i) (h j)) hc]
  simp only [sq,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => cross j i
#print axioms combine
end Clip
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
end
end Clip

namespace Clip
open Real
noncomputable section
def coin (p : ℝ) (i : Bool) := if i then p else 1-p
def iid (n : ℕ) (p : ℝ) (x : Fin n → Bool) := ∏ i, coin p (x i)
lemma prob (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (∀ x, 0 ≤ iid n p x) ∧ (∑ x, iid n p x = 1) := by
  constructor
  · intro x
    unfold iid
    apply Finset.prod_nonneg
    intro i _
    unfold coin
    split
    · exact hp
    · exact sub_nonneg.mpr hu
  · have h : ∑ b, coin p b = 1 := by simp [coin]
    simpa only [iid,h,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Bool) (fun _ => coin p)).symm
lemma tensor (n : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hq : 0 ≤ q) (hv : q ≤ 1) :
    affinity (iid n p) (iid n q) = (√p*√q+√(1-p)*√(1-q))^n := by
  have aux (z : ℝ) (a : 0 ≤ z) (b : z ≤ 1) (x : Fin n → Bool) :
      √(iid n z x) = ∏ i, √(coin z (x i)) := by
    unfold iid
    rw [Real.sqrt_prod]
    intro i _
    unfold coin
    split <;> linarith
  unfold affinity
  simp only [aux p hp hu,aux q hq hv,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Bool) (fun _ b => √(coin p b)*√(coin q b))]
  simp [coin]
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

namespace Clip
open Real
noncomputable section
def rate (n : ℕ) (t : ℝ) := min 1 (1/((n:ℝ)*t))
theorem lower (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (D : ℝ) (g : (Fin n → Bool) → ℝ) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, D^2 * rate n t / 128 ≤ err (iid n p) g (D*cap t p) := by
  let r := √(rate n t)
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have rr : r^2 = rate n t := sq_sqrt (le_min zero_le_one (by positivity))
  have ru : r ≤ 1 := by nlinarith [show r^2 ≤ 1 from rr.le.trans (min_le_left _ _)]
  have rl : 0 ≤ r := sqrt_nonneg _
  have nr : n*t*r^2 ≤ 1 := by
    rw [rr,mul_comm]
    exact (le_div_iff₀ (mul_pos nn ht)).mp (min_le_right _ _)
  let p := t/2
  let q := p-t*r/4
  have pp : 0 < p := by unfold p;linarith
  have pt : p ≤ t := by unfold p;linarith
  have qp : q ≤ p := by unfold q;nlinarith
  have ql : 0 ≤ q := by unfold q p;nlinarith
  have pu := pt.trans hu
  have qu := qp.trans pu
  have a : 3/4 ≤ affinity (iid n p) (iid n q) := by
    let c := t*r^2/8
    have cp : 0 ≤ c := by unfold c;positivity
    have e : (p-q)^2 = c*p := by unfold q c p;ring
    have f := cell p q c pp ql e.le
    have k : p ≤ 1-p := by unfold p;linarith
    have j := cell (1-p) (1-q) c (pp.trans_le k) (sub_nonneg.mpr qu)
      (by rw [show (1-p-(1-q))^2 = (p-q)^2 by ring,e];exact mul_le_mul_of_nonneg_left k cp)
    rw [tensor n p q pp.le pu ql qu]
    let z := √p*√q+√(1-p)*√(1-q)
    have h : -c ≤ z-1 := by unfold z;linarith
    have h0 : 0 ≤ z := by unfold z;positivity
    have b := one_add_mul_le_pow (show (-2:ℝ) ≤ z-1 by linarith) n
    rw [show 1+(z-1) = z by ring] at b
    apply le_trans _ b
    have m := mul_le_mul_of_nonneg_left h nn.le
    unfold c at m
    linarith
  obtain ⟨pa,pb⟩ := prob n p pp.le pu
  obtain ⟨qa,qb⟩ := prob n q ql qu
  have l := two _ _ g (D*cap t p) (D*cap t q) pa qa pb qb a
  have gap : D*cap t q-D*cap t p = -D*r/4 := by
    rw [cap,cap,min_eq_left pt,min_eq_left (qp.trans pt)]
    unfold q
    field_simp
    ring
  rw [gap,show (-D*r/4)^2/8 = D^2*rate n t/128 by rw [← rr];ring] at l
  rcases le_max_iff.mp l with h|h
  · exact ⟨p,⟨pp.le,pu⟩,h⟩
  · exact ⟨q,⟨ql,qu⟩,h⟩
#print axioms lower
end
end Clip
-- Bin Huang, ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Clip
noncomputable section
variable {Ω : Type} [Fintype Ω]
lemma averageRisk (μ : Ω → ℝ) (n : ℕ) (hn : 0 < n) (X : Ω → Fin n → ℝ)
    (V : ℝ) (diag : ∀ i, ∑ o, μ o * (X o i)^2 ≤ V)
    (off : ∀ i j, i ≠ j → ∑ o, μ o * (X o i * X o j) = 0) :
    ∑ o, μ o * ((∑ i, X o i) / (n : ℝ))^2 ≤ V/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have eq (o : Ω) : μ o * ((∑ i, X o i) / (n : ℝ))^2 =
      (∑ i, ∑ j, μ o * (X o i * X o j)) * ((n : ℝ)^2)⁻¹ := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, div_eq_mul_inv]
    ring
  simp_rw [eq]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2)]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, V := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_comm,Finset.sum_eq_single i]
      · simpa only [sq] using diag i
      · exact fun j _ h => off i j (Ne.symm h)
      · simp
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

variable {n : ℕ}
def draws (n : ℕ) (p : Ω → ℝ) (x : Fin n → Ω) := ∏ i, p (x i)
def freq (B : Ω → ℝ) (x : Fin n → Ω) := (∑ i, B (x i)) / n
theorem moment2 (p f : Ω → ℝ) (one : ∑ o, p o = 1)
    (zero : ∑ o, p o * f o = 0) (i j : Fin n) :
    ∑ x, draws n p x * (f (x i) * f (x j)) =
      if i=j then ∑ o, p o * (f o)^2 else 0 := by
  let g := fun k (o : Ω) => p o * ((if k = i then f o else 1) * (if k = j then f o else 1))
  have eq (x : Fin n → Ω) : ∏ k, g k (x k) = draws n p x * (f (x i)*f (x j)) := by
    simp only [g,Finset.prod_mul_distrib,draws];simp
  simp_rw [← eq]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Ω) g]
  split
  · rename_i e
    subst j
    rw [Finset.prod_eq_single i]
    · simp [g,sq]
    · intro k _ hk
      simp [g,hk,one]
    · simp
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,h,zero])

theorem frequency (p B : Ω → ℝ) (hp : ∀ o, 0 ≤ p o) (one : ∑ o, p o = 1)
    (hb : ∀ o, B o = 0 ∨ B o = 1) (hn : 0 < n)
    (t : ℝ) (ht : 0 < t) :
    let b := ∑ o, p o * B o
    ∑ x, draws n p x * (cap t (freq B x) - cap t b)^2 ≤ rate n t := by
  intro b
  have bp (o : Ω) : 0 ≤ B o := by rcases hb o with h|h <;> linarith
  have dn : (0:ℝ) < n := by exact_mod_cast hn
  apply cappedRisk (n := n) _ _ (fun x => Finset.prod_nonneg fun i _ => hp (x i))
    _ (fun x => div_nonneg (Finset.sum_nonneg fun i _ => bp (x i)) dn.le)
    _ _ (Finset.sum_nonneg fun o _ => mul_nonneg (hp o) (bp o)) ht dn
  · let f := fun o => B o - b
    have z : ∑ o, p o * f o = 0 := by
      simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul,b,sub_self]
    have v : ∑ o, p o * (f o)^2 ≤ b := by
      have e (o : Ω) : p o * (f o)^2 = p o*B o*(1-2*b)+p o*b^2 := by
        unfold f
        rcases hb o with h|h <;> rw [h] <;> ring
      simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,one]
      change b*(1-2*b)+1*b^2 ≤ b
      nlinarith [sq_nonneg b]
    have e (x : Fin n → Ω) : freq B x - b = (∑ i, f (x i))/n := by
      simp only [freq,f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      field_simp
    change (∑ x, draws n p x * (freq B x - b)^2) * n ≤ b
    simp_rw [e]
    apply (le_div_iff₀ dn).mp
    refine averageRisk (draws n p) n hn (fun x i => f (x i)) b ?_ ?_
    · intro i
      simpa only [sq] using (moment2 p f one z i i).le.trans (by simp;exact v)
    · intro i j hij
      simpa only [ite_eq_right hij] using moment2 p f one z i j
  · simpa only [draws,one,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Ω) (fun _ => p)).symm
#print axioms frequency
end
end Clip

namespace Clip
noncomputable section
variable {Ω J : Type} [Fintype Ω] [Fintype J] {n : ℕ}
def series (d : J → ℝ) (t c : ℝ) (v : J → ℝ) := c + ∑ j, d j * cap t (v j)
def plug (B : J → Ω → ℝ) (d : J → ℝ) (t c : ℝ) (x : Fin n → Ω) :=
  series d t c (fun j => freq (B j) x)
theorem plugRisk (p : Ω → ℝ) (B : J → Ω → ℝ) (d : J → ℝ) (t c : ℝ)
    (hp : ∀ o, 0 ≤ p o) (one : ∑ o, p o = 1)
    (hb : ∀ j o, B j o = 0 ∨ B j o = 1) (hn : 0 < n) (ht : 0 < t) :
    err (draws n p) (plug B d t c) (series d t c (fun j => ∑ o, p o * B j o))
      ≤ (∑ j, |d j|)^2 * rate n t := by
  let e := fun j (x : Fin n → Ω) => cap t (freq (B j) x) - cap t (∑ o, p o * B j o)
  have h := combine (draws n p) (fun x => Finset.prod_nonneg fun i _ => hp (x i))
    d e (rate n t) (fun j => frequency p (B j) hp one (hb j) hn t ht)
  simpa only [err,plug,series,add_sub_add_left_eq_sub,e,mul_sub,Finset.sum_sub_distrib] using h
#print axioms plugRisk
end
end Clip

namespace Clip
theorem matching (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (D : ℝ) :
    (∃ g : (Fin n → Bool) → ℝ, ∀ p ∈ Set.Icc (0:ℝ) 1,
      err (iid n p) g (D*cap t p) ≤ D^2 * rate n t) ∧
    (∀ g : (Fin n → Bool) → ℝ, ∃ p ∈ Set.Icc (0:ℝ) 1,
      D^2 * rate n t / 128 ≤ err (iid n p) g (D*cap t p)) := by
  let B := fun b : Bool => if b then (1:ℝ) else 0
  refine ⟨⟨fun x => D * cap t (freq B x),?_⟩,lower n hn t ht hu D⟩
  intro p hp
  have pos (b : Bool) : 0 ≤ coin p b := by
    unfold coin
    split
    · exact hp.1
    · exact sub_nonneg.mpr hp.2
  have one : ∑ b, coin p b = 1 := by simp [coin]
  have h := frequency (coin p) B pos one (by intro b;cases b <;> simp [B]) hn t ht
  have eq : ∑ b, coin p b * B b = p := by simp [coin,B]
  dsimp only at h
  rw [eq] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg D))
  unfold err
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  unfold iid draws
  exact le_of_eq (by ring)
#print axioms matching
end Clip
-- Bin Huang, ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Tail
variable {I : Type} [Fintype I]
def feasible (p : I → ℝ) (t : ℝ) : Set (I → ℝ) :=
  {w | w ∈ Set.Icc 0 p ∧ ∑ i, w i = t}
noncomputable def cost (x w : I → ℝ) (t : ℝ) := (∑ i, w i * x i) / t
noncomputable def risk (p : I → ℝ) (t : ℝ) (x : I → ℝ) :=
  sInf ((fun w => cost x w t) '' feasible p t)
structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  one : ∑ i, p i = 1

theorem attain (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (x : I → ℝ) :
    ∃ w ∈ feasible P.p t, risk P.p t x = cost x w t ∧
      ∀ v ∈ feasible P.p t, cost x w t ≤ cost x v t := by
  have ne : (feasible P.p t).Nonempty := by
    refine ⟨fun i => t * P.p i, ⟨fun i => mul_nonneg ht.le (P.pos i),
      fun i => mul_le_of_le_one_left (P.pos i) hu⟩, ?_⟩
    rw [← Finset.mul_sum,P.one,mul_one]
  have comp : IsCompact (feasible P.p t) := by
    change IsCompact (Set.Icc (0 : I → ℝ) P.p ∩ {w | ∑ i, w i = t})
    apply isCompact_Icc.inter_right
    exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have cont : Continuous (fun w => cost x w t) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).div_const _
  obtain ⟨w,hw,h⟩ := comp.exists_isMinOn ne cont.continuousOn
  refine ⟨w,hw,?_,fun v hv => h hv⟩
  exact IsLeast.csInf_eq ⟨⟨w,hw,rfl⟩,by rintro _ ⟨v,hv,rfl⟩; exact h hv⟩
end Tail

namespace Tail
variable {I : Type} [Fintype I]
theorem mono (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (x y : I → ℝ) (h : ∀ i, x i ≤ y i) : risk P.p t x ≤ risk P.p t y := by
  obtain ⟨w,hw,ew,mw⟩ := attain P t ht hu x
  obtain ⟨v,hv,ev,_⟩ := attain P t ht hu y
  rw [ew,ev]
  exact (mw v hv).trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (hv.1.1 i)) ht.le)

structure Support (I : Type) where
  S : I → Set ℝ
  l : I → ℝ
  u : I → ℝ
  low : ∀ i, IsLeast (S i) (l i)
  high : ∀ i, IsGreatest (S i) (u i)

def widths (A B : Support I) (F : (I → ℝ) → (I → ℝ) → ℝ) :=
  {d | ∃ x y, (∀ i, x i ∈ A.S i) ∧ (∀ i, y i ∈ B.S i) ∧ d = F x y}

omit [Fintype I] in
theorem envelope (A B : Support I) (F : (I → ℝ) → (I → ℝ) → ℝ)
    (h : ∀ x y z w, (∀ i, x i ≤ z i) → (∀ i, w i ≤ y i) → F x y ≤ F z w) :
    IsLeast (widths A B F) (F A.l B.u) ∧ IsGreatest (widths A B F) (F A.u B.l) ∧
    ∀ a b, (∀ d ∈ widths A B F, a ≤ d ∧ d ≤ b) → F A.u B.l - F A.l B.u ≤ b-a := by
  have lo : F A.l B.u ∈ widths A B F :=
    ⟨_,_,fun i => (A.low i).1,fun i => (B.high i).1,rfl⟩
  have hi : F A.u B.l ∈ widths A B F :=
    ⟨_,_,fun i => (A.high i).1,fun i => (B.low i).1,rfl⟩
  refine ⟨⟨lo,?_⟩,⟨hi,?_⟩,fun a b hab => sub_le_sub (hab _ hi).2 (hab _ lo).1⟩
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    exact h _ _ _ _ (fun i => (A.low i).2 (hx i)) (fun i => (B.high i).2 (hy i))
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    exact h _ _ _ _ (fun i => (A.high i).2 (hx i)) (fun i => (B.low i).2 (hy i))

noncomputable def effect (P : Law I) (t : ℝ) (joint : Bool) (x y : I → ℝ) :=
  if joint then risk P.p t (fun i => x i - y i) else risk P.p t x - risk P.p t y

theorem sharp (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (joint : Bool)
    (A B : Support I) :
    let F := effect P t joint
    IsLeast (widths A B F) (F A.l B.u) ∧ IsGreatest (widths A B F) (F A.u B.l) ∧
    ∀ a b, (∀ d ∈ widths A B F, a ≤ d ∧ d ≤ b) → F A.u B.l - F A.l B.u ≤ b-a := by
  apply envelope
  intro x y z w hx hy
  unfold effect
  split
  · exact mono P t ht hu _ _ fun i => sub_le_sub (hx i) (hy i)
  · exact sub_le_sub (mono P t ht hu _ _ hx) (mono P t ht hu _ _ hy)
#print axioms sharp
end Tail

namespace Tail
variable {I : Type} [Fintype I]
theorem modulus (P : Law I) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (x y : I → ℝ) (h : ∀ i, x i ≤ y i) (D : ℝ) (hd : ∀ i, y i - x i ≤ D) :
    risk P.p t y - risk P.p t x ≤
      min D ((∑ i, P.p i * (y i - x i)) / t) := by
  obtain ⟨w,hw,ew,_⟩ := attain P t ht hu x
  obtain ⟨v,_,ev,mv⟩ := attain P t ht hu y
  rw [ew,ev]
  apply le_trans (sub_le_sub (mv w hw) (le_refl _))
  unfold cost
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine le_min ((div_le_iff₀ ht).mpr ?_) (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw.1.2 i)
      (sub_nonneg.mpr (h i))) ht.le)
  calc
    _ ≤ ∑ i, w i * D := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hd i) (hw.1.1 i)
    _ = D * t := by rw [← Finset.sum_mul, hw.2, mul_comm]
#print axioms modulus
end Tail
namespace Tail
variable {I : Type} [Fintype I]
lemma exchange (P : Law I) (x w : I → ℝ) (t : ℝ) (ht : 0 < t)
    (hw : w ∈ feasible P.p t) (best : ∀ v ∈ feasible P.p t, cost x w t ≤ cost x v t)
    (a b : I) (ha : w a < P.p a) (hb : 0 < w b) : x b ≤ x a := by
  classical
  by_contra! h
  have ne : a ≠ b := fun e => by rw [e] at h;exact lt_irrefl _ h
  let d := min (P.p a-w a) (w b)
  have hd : 0 < d := lt_min (sub_pos.mpr ha) hb
  have da : d ≤ P.p a-w a := min_le_left _ _
  have db : d ≤ w b := min_le_right _ _
  let v := fun i => w i + (if i = a then d else 0) - (if i = b then d else 0)
  have hv : v ∈ feasible P.p t := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      change 0 ≤ v i
      unfold v
      split_ifs <;> subst_vars <;> first | linarith | linarith [show 0 ≤ w i from hw.1.1 i]
    · intro i
      unfold v
      by_cases e : i=a
      · subst i; simp [ne];linarith
      · simp only [e,ite_false,add_zero]
        split <;> linarith [hw.1.2 i]
    · simp [v,Finset.sum_sub_distrib,Finset.sum_add_distrib,hw.2]
  have k := (div_le_div_iff_of_pos_right ht).mp (best v hv)
  simp only [v,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at k
  linarith [mul_pos hd (sub_pos.mpr h)]

lemma saturation (P : Law I) (x w B : I → ℝ) (t : ℝ) (ht : 0 < t)
    (hw : w ∈ feasible P.p t) (best : ∀ v ∈ feasible P.p t, cost x w t ≤ cost x v t)
    (hb : ∀ i, B i = 0 ∨ B i = 1)
    (ord : ∀ i j, B i = 1 → B j = 0 → x i < x j) :
    ∑ i, w i * B i = min (∑ i, P.p i * B i) t := by
  have l : ∑ i, w i * B i ≤ ∑ i, P.p i * B i := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hw.1.2 i) (by rcases hb i with h|h <;> linarith)
  have u : ∑ i, w i * B i ≤ t := (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_of_le_one_right (show 0 ≤ w i from hw.1.1 i)
      (show B i ≤ 1 by rcases hb i with h|h <;> linarith)).trans_eq hw.2
  apply le_antisymm (le_min l u)
  by_contra! h
  obtain ⟨k,m⟩ := lt_min_iff.mp h
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt k
  rw [← hw.2] at m
  obtain ⟨j,_,hj⟩ := Finset.exists_lt_of_sum_lt m
  rcases hb i with a|a
  · simp [a] at hi
  rcases hb j with b|b
  · simp [a] at hi
    simp [b] at hj
    exact (ord i j a b).not_ge (exchange P x w t ht hw best i j hi hj)
  · simp [b] at hj
end Tail
namespace Tail
open Clip
variable {I J : Type} [Fintype I] [Fintype J]
def grid (x : I → ℝ) (B : J → I → ℝ) (d : J → ℝ) (c : ℝ) :=
  (∀ i, x i = c - ∑ j, d j * B j i) ∧
  ∀ j, d j ≠ 0 → ∀ i k, B j i = 1 → B j k = 0 → x i < x k

theorem layers (P : Law I) (x : I → ℝ) (B : J → I → ℝ) (d : J → ℝ) (c t : ℝ)
    (ht : 0 < t) (hu : t ≤ 1) (hb : ∀ j i, B j i = 0 ∨ B j i = 1)
    (g : grid x B d c) :
    risk P.p t x = c - ∑ j, d j * cap t (∑ i, P.p i * B j i) := by
  obtain ⟨w,hw,eq,best⟩ := attain P t ht hu x
  have h (j : J) : (∑ i, w i * (d j * B j i)) =
      (d j * cap t (∑ i, P.p i * B j i))*t := by
    by_cases hd : d j = 0
    · simp [hd]
    have e := saturation P x w (B j) t ht hw best (hb j) (g.2 j hd)
    rw [mul_assoc,cap,div_mul_cancel₀ _ ht.ne',← e,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eq,cost,div_eq_iff ht.ne']
  simp only [g.1,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2,Finset.mul_sum]
  rw [Finset.sum_comm,sub_mul,Finset.sum_mul]
  simp_rw [h]
  ring

theorem widthRate (P : Law I) (l u : I → ℝ) (B : J → I → ℝ) (a b : J → ℝ)
    (c d t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (hb : ∀ j i, B j i = 0 ∨ B j i = 1)
    (gl : grid l B a c) (gu : grid u B b d) (n : ℕ) (hn : 0 < n) :
    err (draws n P.p) (plug B (a-b) t (d-c)) (risk P.p t u - risk P.p t l)
      ≤ (∑ j, |a j-b j|)^2 * rate n t := by
  have e : risk P.p t u - risk P.p t l =
      series (a-b) t (d-c) (fun j => ∑ i, P.p i * B j i) := by
    rw [layers P _ _ _ _ _ ht hu hb gu,layers P _ _ _ _ _ ht hu hb gl]
    simp only [series,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [e]
  exact plugRisk P.p B (a-b) t (d-c) P.pos P.one hb hn ht
#print axioms widthRate
end Tail

namespace Tail
open Clip
noncomputable section
def lowPair (D : ℝ) (i : Bool) := if i then -D else 0
theorem pairValue (p D t : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ D)
    (ht : 0 < t) (hu : t ≤ 1) :
    risk (coin p) t 0 - risk (coin p) t (lowPair D) = D * cap t p := by
  let P : Law Bool := ⟨coin p,fun i => by
    unfold coin
    split
    · exact hp.1
    · exact sub_nonneg.mpr hp.2,by simp [coin]⟩
  let B := fun (_ : Unit) (i : Bool) => if i then (1:ℝ) else 0
  have hb : ∀ j i, B j i = 0 ∨ B j i = 1 := by intro j i;cases i <;> simp [B]
  have gl : grid (lowPair D) B (fun _ => D) 0 := by
    constructor
    · intro i;cases i <;> simp [lowPair,B]
    · intro j h i k a b
      cases i <;> cases k <;> simp_all [B,lowPair]
      exact lt_of_le_of_ne hd (Ne.symm h)
  have gu : grid 0 B (fun _ => 0) 0 := by simp [grid]
  change risk P.p t 0 - risk P.p t (lowPair D) = _
  rw [layers P _ _ _ _ _ ht hu hb gu,layers P _ _ _ _ _ ht hu hb gl]
  simp [B,P,coin]

theorem widthLower (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (D : ℝ) (hd : 0 ≤ D) (g : (Fin n → Bool) → ℝ) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, D^2 * rate n t / 128 ≤
      err (iid n p) g (risk (coin p) t 0 - risk (coin p) t (lowPair D)) := by
  obtain ⟨p,hp,h⟩ := lower n hn t ht hu D g
  exact ⟨p,hp,by rw [pairValue p D t hp hd ht hu];exact h⟩
#print axioms widthLower
end
end Tail
