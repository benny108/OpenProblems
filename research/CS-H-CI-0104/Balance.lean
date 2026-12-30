import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace GPS
variable {X : Type} [Fintype X]
noncomputable section
open scoped Classical
def avg (q r : X → ℝ) (x : X) := (q x + r x)/2
def test (p q r : X → ℝ) (x : X) : ℝ := if p x < avg q r x then 1 else 0
def rule (f : X → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1
def reject (p f : X → ℝ) := ∑ x, p x * f x
def miss (p f : X → ℝ) := ∑ x, p x * (1-f x)
def loss (p q r f : X → ℝ) := reject p f + max (miss q f) (miss r f)
def overlap (p q r : X → ℝ) := ∑ x, min (p x) (avg q r x)

theorem exactTest (p q r : X → ℝ) (e : X ≃ X)
    (hp : ∀ x, p (e x) = p x) (hq : ∀ x, q (e x) = r x) (hr : ∀ x, r (e x) = q x) :
    rule (test p q r) ∧ loss p q r (test p q r) = overlap p q r ∧
    ∀ f, rule f → overlap p q r ≤ loss p q r f := by
  have inv (x : X) : test p q r (e x) = test p q r x := by
    have he : avg q r (e x) = avg q r x := by unfold avg; rw [hq,hr,add_comm]
    unfold test
    rw [hp,he]
  have eq : miss q (test p q r) = miss r (test p q r) := by
    unfold miss
    rw [← Equiv.sum_comp e (fun x => q x * (1-test p q r x))]
    simp only [hq,inv]
  have mix (f : X → ℝ) : miss (avg q r) f = (miss q f + miss r f)/2 := by
    unfold miss avg
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intros
    ring
  refine ⟨?_,?_,?_⟩
  · intro x
    unfold test
    split <;> simp
  · have h : max (miss q (test p q r)) (miss r (test p q r)) = miss (avg q r) (test p q r) := by
      rw [mix,eq,max_self]; ring
    rw [loss,h,reject,miss,overlap,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : p x < avg q r x
    · simp [test,hx,min_eq_left hx.le]
    · simp [test,hx,min_eq_right (le_of_not_gt hx)]
  · intro f hf
    refine le_trans (b := reject p f + miss (avg q r) f) ?_ ?_
    · rw [reject,miss,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      rcases le_total (p x) (avg q r x) with h|h
      · rw [min_eq_left h]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hf x).2)]
      · rw [min_eq_right h]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (hf x).1]
    · rw [loss,mix]
      linarith [le_max_left (miss q f) (miss r f),le_max_right (miss q f) (miss r f)]
#print axioms exactTest
end
end GPS
namespace GPS
noncomputable section
variable {n : ℕ}
def orient (a b : ℝ) := a*(1-b)/(a*(1-b)+b*(1-a))
def coin (s : ℝ) (u : Bool) := if u then s else 1-s
def signs (s : Fin n → ℝ) (x : Fin n → Bool) := ∏ i, coin (s i) (x i)
def nullLaw (n : ℕ) := signs (fun _ : Fin n => 1/2)
def reverseLaw (s : Fin n → ℝ) := signs (fun i => 1-s i)
theorem normalized (s : Fin n → ℝ) : ∑ x, signs s x = 1 := by
  have h (i : Fin n) : ∑ b, coin (s i) b = 1 := by simp [coin]
  simpa only [signs,h,Finset.prod_const_one] using (Fintype.prod_sum (κ:=fun _ : Fin n => Bool)
    (fun i b => coin (s i) b)).symm

theorem balance (a : ℝ) (ha : 0 < a) (hb : a < 1) : orient a a = 1/2 := by
  have h := mul_pos ha (sub_pos.mpr hb)
  unfold orient
  rw [div_eq_div_iff (by linarith) (by norm_num)]
  ring

theorem matched (s : Fin n → ℝ) :
    let p := nullLaw n
    let q := signs s
    let r := reverseLaw s
    rule (test p q r) ∧ loss p q r (test p q r) = overlap p q r ∧
    ∀ f, rule f → overlap p q r ≤ loss p q r f := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun x i => !(x i),fun x i => !(x i),by intro x; funext i; simp,
      by intro x; funext i; simp⟩
  apply exactTest _ _ _ flip
  all_goals
    intro x
    simp only [nullLaw,reverseLaw,signs]
    apply Finset.prod_congr rfl
    intro i _
    change coin _ (!(x i)) = coin _ (x i)
    cases x i <;> norm_num [coin]
#print axioms matched
end
end GPS
namespace GPS
noncomputable section
variable {n : ℕ}
def mark (b : Bool) : ℝ := if b then 1 else -1

theorem moment (s : Fin n → ℝ) (i j : Fin n) (h : i ≠ j) :
    ∑ x, signs s x * (mark (x i) * mark (x j)) = (2*s i-1)*(2*s j-1) := by
  let f := fun k (b : Bool) => coin (s k) b *
    ((if k = i then mark b else 1) * (if k = j then mark b else 1))
  have eq (x : Fin n → Bool) : ∏ k, f k (x k) = signs s x * (mark (x i)*mark (x j)) := by
    simp only [f,Finset.prod_mul_distrib,signs];simp
  have row (k : Fin n) : ∑ b, f k b =
      (if k = i then 2*s k-1 else 1)*(if k = j then 2*s k-1 else 1) := by
    by_cases a : k = i
    · subst k; simp [f,h,coin,mark];ring
    by_cases b : k = j
    · subst k; simp [f,Ne.symm h,coin,mark];ring
    simp [f,a,b,coin,mark]
  rw [← show (∏ k, ∑ b, f k b) = (2*s i-1)*(2*s j-1) by
    simp only [row, Finset.prod_mul_distrib];simp]
  rw [Fintype.prod_sum (κ:= fun _ : Fin n => Bool) f]
  exact Finset.sum_congr rfl fun x _ => (eq x).symm

theorem signal (s : Fin n → ℝ) (i j : Fin n) (h : i ≠ j) :
    |(2*s i-1)*(2*s j-1)| ≤ 2*(1-overlap (nullLaw n) (signs s) (reverseLaw s)) := by
  let p := nullLaw n
  let q := signs s
  let r := reverseLaw s
  let z := fun x : Fin n → Bool => mark (x i)*mark (x j)
  have a : ∑ x, p x * z x = 0 := by
    simpa [p,nullLaw,z] using moment (fun _ => 1/2) i j h
  have b : ∑ x, q x * z x = (2*s i-1)*(2*s j-1) := moment s i j h
  have c : ∑ x, r x * z x = (2*s i-1)*(2*s j-1) := by
    change ∑ x, signs (fun k => 1-s k) x * (mark (x i)*mark (x j)) = _
    rw [moment _ i j h];ring
  have m : ∑ x, avg q r x = 1 := by
    simp only [avg,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,q,r,reverseLaw,normalized]
    norm_num
  have e : ∑ x, (avg q r x - p x)*z x = (2*s i-1)*(2*s j-1) := by
    have aux (x : Fin n → Bool) : (avg q r x - p x)*z x = (q x*z x + r x*z x)* (1/2) - p x*z x := by unfold avg;ring
    simp only [aux,Finset.sum_sub_distrib,a,← Finset.sum_mul,Finset.sum_add_distrib,b,c]
    ring
  rw [← e]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have np : ∑ x, p x = 1 := normalized _
  calc
    _ ≤ ∑ x, (avg q r x + p x - 2 * min (p x) (avg q r x)) := by
      apply Finset.sum_le_sum
      intro x _
      have hz : |z x| = 1 := by simp [z,mark];split_ifs <;> norm_num
      rw [abs_mul,hz,mul_one]
      rcases le_total (p x) (avg q r x) with l|l
      · rw [min_eq_left l,abs_of_nonneg (sub_nonneg.mpr l)];linarith
      · rw [min_eq_right l,abs_of_nonpos (sub_nonpos.mpr l)];linarith
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,m,np,← Finset.mul_sum]
      change 1+1-2*overlap p q r = 2*(1-overlap p q r)
      ring
end
end GPS
namespace GPS
variable {n : ℕ}
theorem boundary (s : Fin n → ℝ) :
    overlap (nullLaw n) (signs s) (reverseLaw s) < 1 ↔
      ∃ i j, i ≠ j ∧ s i ≠ 1/2 ∧ s j ≠ 1/2 := by
  constructor
  · intro h
    by_contra hn
    have eq (x : Fin n → Bool) : avg (signs s) (reverseLaw s) x = nullLaw n x := by
      by_cases ex : ∃ i, s i ≠ 1/2
      · obtain ⟨i,hi⟩ := ex
        have same (j : Fin n) (hj : j ∈ Finset.univ.erase i) : s j = 1/2 := by
          by_contra hj'
          exact hn ⟨j,i,(Finset.mem_erase.mp hj).1,hj',hi⟩
        let u := ∏ j ∈ Finset.univ.erase i, coin (1/2) (x j)
        have splitAt (v : Fin n → ℝ) (hv : ∀ j ∈ Finset.univ.erase i, v j = 1/2) :
            signs v x = u * coin (v i) (x i) := by
          unfold signs
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
          congr 1
          exact Finset.prod_congr rfl fun j hj => by rw [hv j hj]
        unfold avg reverseLaw nullLaw
        rw [splitAt s same,splitAt (fun j => 1-s j) (by intro j hj;rw [same j hj];ring),
          splitAt (fun _ => 1/2) (by intros;rfl)]
        unfold coin
        split <;> ring
      · push Not at ex
        have er : (fun i => 1-s i) = fun _ => (1/2 : ℝ) := by funext i;rw [ex i];ring
        unfold avg reverseLaw nullLaw
        rw [er,funext ex];ring
    have e : overlap (nullLaw n) (signs s) (reverseLaw s) = 1 := by
      simp only [overlap,eq,min_self]
      exact normalized _
    linarith
  · rintro ⟨i,j,h,hi,hj⟩
    have a : 2*s i-1 ≠ 0 := by intro e;apply hi;linarith
    have b : 2*s j-1 ≠ 0 := by intro e;apply hj;linarith
    linarith [signal s i j h,abs_pos.mpr (mul_ne_zero a b)]
#print axioms boundary
end GPS
namespace GPS
variable {X : Type} [Fintype X]
lemma complement (p f : X → ℝ) (hp : ∑ x, p x = 1) :
    miss p f = 1 - reject p f := by
  simp only [miss,mul_sub,mul_one,Finset.sum_sub_distrib,hp,reject]

theorem calibrate (p q r : X → ℝ) (hp : ∑ x, p x = 1)
    (hq : ∑ x, q x = 1) (hr : ∑ x, r x = 1) (pos : ∀ x, 0 ≤ p x)
    (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    (∃ g, rule g ∧ reject p g ≤ α ∧ α < reject q g ∧ α < reject r g) ↔
    (∃ f, rule f ∧ loss p q r f < 1) := by
  constructor
  · rintro ⟨g,hg,h0,h1,h2⟩
    refine ⟨g,hg,?_⟩
    rw [loss,complement q g hq,complement r g hr,← lt_sub_iff_add_lt',max_lt_iff]
    constructor <;> linarith
  · rintro ⟨f,hf,h⟩
    let d := min α (1-α)
    have hd : 0 < d := lt_min ha (sub_pos.mpr hb)
    let g := fun x => α + d*(f x - reject p f)
    have e (s : X → ℝ) (hs : ∑ x, s x = 1) :
        reject s g = α + d*(reject s f - reject p f) := by
      have aux (x : X) : s x*g x = s x*α + d*(s x*f x - s x*reject p f) := by
        unfold g;ring
      unfold reject at *
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
        ← Finset.mul_sum,one_mul,hs,aux]
    have l : 0 ≤ reject p f := Finset.sum_nonneg fun i _ => mul_nonneg (pos i) (hf i).1
    have u : reject p f ≤ 1 := (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_of_le_one_right (pos i) (hf i).2).trans_eq hp
    refine ⟨g,?_,by rw [e p hp];simp,?_⟩
    · intro x
      unfold g
      have lb : d*(-1) ≤ d*(f x - reject p f) :=
        mul_le_mul_of_nonneg_left (by linarith [(hf x).1]) hd.le
      have ub : d*(f x - reject p f) ≤ d*1 :=
        mul_le_mul_of_nonneg_left (by linarith [(hf x).2]) hd.le
      have hda : d ≤ α := min_le_left _ _
      have hdb : d ≤ 1-α := min_le_right _ _
      constructor <;> linarith
    · rw [loss,complement q f hq,complement r f hr] at h
      rw [e q hq,e r hr]
      constructor <;> apply lt_add_of_pos_right <;> apply mul_pos hd <;> apply sub_pos.mpr <;>
        linarith [le_max_left (1-reject q f) (1-reject r f),le_max_right (1-reject q f) (1-reject r f)]
end GPS

namespace GPS
theorem link (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    0 < orient a b ∧ orient a b < 1 ∧ orient b a = 1-orient a b ∧
    (orient a b = 1/2 ↔ a=b) := by
  have l := mul_pos ha.1 (sub_pos.mpr hb.2)
  have r := mul_pos hb.1 (sub_pos.mpr ha.2)
  have d := add_pos l r
  refine ⟨div_pos l d,(div_lt_iff₀ d).mpr (by linarith),?_,?_⟩
  · unfold orient
    rw [add_comm (b*(1-a)),div_eq_iff d.ne',sub_mul,div_mul_cancel₀ _ d.ne']
    ring
  · constructor
    · intro h
      unfold orient at h
      rw [div_eq_iff d.ne'] at h
      linarith
    · rintro rfl
      exact balance a ha.1 ha.2

theorem level {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i ∧ a i < 1)
    (hb : ∀ i, 0 < b i ∧ b i < 1) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    let s := fun i => orient (a i) (b i)
    (∃ f, rule f ∧ reject (nullLaw n) f ≤ α ∧ α < reject (signs s) f ∧
      α < reject (reverseLaw s) f) ↔ ∃ i j, i ≠ j ∧ a i ≠ b i ∧ a j ≠ b j := by
  intro s
  have pos (x : Fin n → Bool) : 0 ≤ nullLaw n x := by
    unfold nullLaw signs
    apply Finset.prod_nonneg
    intro i _
    unfold coin
    split <;> norm_num
  rw [calibrate (nullLaw n) (signs s) (reverseLaw s) (normalized _) (normalized _) (normalized _) pos α h0 h1]
  have he : ∀ i, s i = 1/2 ↔ a i = b i := fun i => (link _ _ (ha i) (hb i)).2.2.2
  have hh := boundary s
  simp only [ne_eq,he] at hh
  rw [← hh]
  obtain ⟨hf,eq,opt⟩ := matched s
  constructor
  · rintro ⟨f,hf',lt⟩
    exact (opt f hf').trans_lt lt
  · intro lt
    exact ⟨_,hf,eq.trans_lt lt⟩
#print axioms level
end GPS
