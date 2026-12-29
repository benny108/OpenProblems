import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0051. Identification and adaptation under dependent proxy errors.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051.Identification
open Finset Real
variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)
theorem total (n : ℕ) (p : S → ℝ) : ∑ x, iid n p x = (∑ i, p i)^n := by
  simpa [iid] using (Fintype.prod_sum (κ:=fun _ : Fin n => S) (fun _ i => p i)).symm
def mean (ν f : S → ℝ) := ∑ x, ν x * f x
theorem control (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n * (1-n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ,mul_assoc]
    apply le_trans _ ih
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (sq_nonneg x)]) (by positivity)

theorem jointOverlap (p g : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (sp : ∑ s, p s = 1) (sg : ∑ s, p s * g s = 1)
    (sq : ∑ s, p s * g s ^ 2 ≤ 5/4) :
    3/4 ≤ ∑ s, min (p s) (p s * g s) := by
  have h (s : S) :
      3/2 * (p s*g s) - p s / 8 - (p s*g s^2)/2 ≤ min (p s) (p s*g s) := by
    exact le_min (by linarith [mul_nonneg (hp s) (sq_nonneg (g s - 3/2))])
      (by linarith [mul_nonneg (hp s) (sq_nonneg (g s - 1/2))])
  refine le_trans ?_ (sum_le_sum fun i _ => h i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sg]
  simp only [div_eq_mul_inv, ← sum_mul, sp]
  linarith

theorem productOverlap (n : ℕ) (p g : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (sp : ∑ s, p s = 1) (sg : ∑ s, p s * g s = 1)
    (sq : (n:ℝ)*((∑ s, p s*g s^2)-1) ≤ 1/16) :
    3/4 ≤ ∑ x, min (iid n p x) (iid n (fun s => p s*g s) x) := by
  have mul (x : Fin n → S) : iid n (fun s => p s*g s) x = iid n p x * iid n g x :=
    prod_mul_distrib
  simp only [mul]
  refine jointOverlap _ _ (fun x => prod_nonneg fun i _ => hp _) (by rw [total,sp,one_pow]) ?_ ?_
  · simp only [← mul]
    rw [total,sg,one_pow]
  have e (x : Fin n → S) : iid n p x * iid n g x ^ 2 =
      iid n (fun s => p s*g s^2) x := by simp only [iid,prod_mul_distrib,prod_pow]
  simp only [e]
  rw [total]
  let a := ∑ s, p s*g s^2
  have ha : 0 ≤ a := sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  change a^n ≤ 5/4
  rcases le_total a 1 with h|h
  · linarith [show a^n ≤ 1 from pow_le_one₀ ha h]
  have z := control (a-1) (sub_nonneg.mpr h) n
  rw [show 1+(a-1)=a by ring] at z
  change (n:ℝ)*(a-1) ≤ 1/16 at sq
  linarith [mul_le_mul_of_nonneg_left sq (pow_nonneg ha n)]

def close (n : ℕ) (p q : S → ℝ) :=
  3/4 ≤ ∑ x, min (iid n p x) (iid n q x)

theorem near (n : ℕ) (p q : S → ℝ) (r : ℝ)
    (hp : ∀ i, 1/16 ≤ p i) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hd : ∀ i, |q i-p i| ≤ r/64)
    (hk : Fintype.card S ≤ 8) (hn : (n:ℝ)*r^2 ≤ 1) : close n p q := by
  let g := fun i => q i/p i
  have e (i : S) : p i*g i = q i := mul_div_cancel₀ _ (by linarith [hp i])
  have b (i : S) : p i*g i^2 ≤ 2*q i-p i+r^2/256 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    rw [sq_abs,← e i] at h
    have u : p i*(g i-1)^2 ≤ r^2/256 := by
      apply le_of_mul_le_mul_left _ (show 0 < p i by linarith [hp i])
      linarith [mul_le_mul_of_nonneg_right (hp i) (sq_nonneg r)]
    linarith [e i]
  have a := sum_le_sum (s:=univ) (fun i _ => b i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sp,sq,sum_const,card_univ,nsmul_eq_mul] at a
  have hk' : (Fintype.card S : ℝ) ≤ 8 := by exact_mod_cast hk
  have c : (∑ i, p i*g i^2)-1 ≤ r^2/32 := by
    linarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg r)]
  have v := productOverlap n p g (fun i => by linarith [hp i]) sp (by simp only [e,sq])
    (by linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  unfold close
  simpa only [e] using v

variable {U : Type} [Fintype U]
def joint (p : S → ℝ) (q : U → ℝ) (o : S × U) := p o.1*q o.2
abbrev Triple := Bool × Bool × Bool
abbrev Pair := Bool × Bool
def bit (i : Bool) : ℝ := if i then 1 else -1
def routine (t a b z : ℝ) (o : Triple) :=
  (1+bit o.1*bit o.2.1*(t*a)+bit o.1*bit o.2.2*(t*b)+bit o.2.1*bit o.2.2*z)/8
def audit (t : ℝ) (o : Pair) := (1+bit o.1*bit o.2*t)/4
def model (l τ ρ t a b z : ℝ) :=
  0 ≤ t ∧ t ≤ τ ∧ l ≤ a ∧ a ≤ 1/2 ∧ l ≤ b ∧ b ≤ 1/2 ∧ |z-a*b| ≤ ρ ∧
  ∀ i j, 0 ≤ (1+bit i*a+bit j*b+bit i*bit j*z)/4
abbrev Sample (n m : ℕ) := (Fin n → Triple) × (Fin m → Pair)
theorem routineTotal (t a b z : ℝ) : ∑ i, routine t a b z i = 1 := by
  simp [routine,bit,Fintype.sum_prod_type]
  ring
theorem auditTotal (t : ℝ) : ∑ i, audit t i = 1 := by
  simp [audit,bit,Fintype.sum_prod_type]
  ring
theorem baseline {t a z : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (ha : 0 ≤ a) (hb : a ≤ 1/4) (hz : 0 ≤ z) (hv : z ≤ 1/16) :
    ∀ o, 1/16 ≤ routine t a a z o := by
  have h : 0 ≤ t*a := by positivity
  have k : t*a ≤ 1/8 := by nlinarith [mul_le_mul hu hb ha (by norm_num)]
  rintro ⟨i,j,u⟩
  cases i <;> cases j <;> cases u <;> simp [routine,bit] <;> linarith

theorem auditBase {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    ∀ o, 1/16 ≤ audit t o := by
  rintro ⟨i,j⟩
  cases i <;> cases j <;> simp [audit,bit] <;> linarith

theorem submodel {l τ ρ t a z : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (hu : t ≤ τ)
    (ha : l ≤ a) (hb : a ≤ 1/4) (hz : 0 ≤ z) (hv : z ≤ 1/16)
    (hc : |z-a^2| ≤ ρ) : model l τ ρ t a a z := by
  refine ⟨ht,hu,ha,by linarith,ha,by linarith,by simpa [sq] using hc,?_⟩
  intro i j
  cases i <;> cases j <;> simp [bit] <;> linarith

def radius (m : ℕ) (τ : ℝ) := if m = 0 then τ else 1/Real.sqrt (m:ℝ)
theorem resolution (n : ℕ) (τ : ℝ) (ht : 0 < τ) :
    0 < radius n τ ∧ (n:ℝ)*(radius n τ)^2 ≤ 1 := by
  unfold radius
  split
  · rename_i e
    subst n
    simpa using ht
  rename_i h
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  refine ⟨by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt hn.le,one_pow,mul_div_cancel₀ _ hn.ne']

def mx (p : Triple → ℝ) := mean p (fun o => bit o.1*bit o.2.1)
def my (p : Triple → ℝ) := mean p (fun o => bit o.1*bit o.2.2)
def mz (p : Triple → ℝ) := mean p (fun o => bit o.2.1*bit o.2.2)
def symmetric (p : Triple → ℝ) :=
  ∀ i j k : Bool, p (i,j,k) = p (!i,!j,!k)

theorem recover (p : Triple → ℝ) (sp : ∑ i, p i = 1) (hs : symmetric p)
    (t a b z : ℝ) :
    p = routine t a b z ↔ mx p = t*a ∧ my p = t*b ∧ mz p = z := by
  constructor
  · rintro rfl
    simp [mx,my,mz,mean,routine,Fintype.sum_prod_type,bit]
    exact ⟨by ring,by ring,by ring⟩
  rintro ⟨h1,h2,h3⟩
  have u := hs true true true
  have v := hs true true false
  have w := hs true false true
  have r := hs true false false
  simp [mx,my,mz,mean,Fintype.sum_prod_type,bit] at sp h1 h2 h3 u v w r
  funext o
  obtain ⟨i,j,k⟩ := o
  cases i <;> cases j <;> cases k <;> simp [routine,bit] <;> linarith

def allowed (l ρ a b z : ℝ) :=
  l ≤ a ∧ a ≤ 1/2 ∧ l ≤ b ∧ b ≤ 1/2 ∧ |z-a*b| ≤ ρ ∧
    a+b ≤ 1+z ∧ |a-b| ≤ 1-z

theorem cellTest {l τ ρ t a b z : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (hu : t ≤ τ) :
    model l τ ρ t a b z ↔ allowed l ρ a b z := by
  constructor
  · rintro ⟨_,_,ha,hA,hb,hB,hc,h⟩
    have f := h false false
    have g := h false true
    have k := h true false
    simp [bit] at f g k
    exact ⟨ha,hA,hb,hB,hc,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rintro ⟨ha,hA,hb,hB,hc,h,g⟩
  rw [abs_le] at g
  refine ⟨ht,hu,ha,hA,hb,hB,hc,?_⟩
  intro i j
  cases i <;> cases j <;> simp [bit] <;> linarith

def compatible (p : Triple → ℝ) (l τ ρ s : ℝ) :=
  ∃ a b z, model l τ ρ s a b z ∧ p = routine s a b z

theorem positiveCase (p : Triple → ℝ) (sp : ∑ i, p i = 1) (hs : symmetric p)
    (l τ ρ s : ℝ) (hl : 0 < l) (ht : 0 < s) (hu : s ≤ τ) :
    compatible p l τ ρ s ↔
    allowed l ρ (mx p/s) (my p/s) (mz p) := by
  constructor
  · rintro ⟨a,b,z,h,e⟩
    obtain ⟨u,v,w⟩ := (recover p sp hs s a b z).mp e
    rw [u,v,w,mul_div_cancel_left₀ _ ht.ne',mul_div_cancel_left₀ _ ht.ne']
    exact (cellTest hl ht.le hu).mp h
  intro h
  refine ⟨_,_,_,(cellTest hl ht.le hu).mpr h,(recover p sp hs _ _ _ _).mpr ?_⟩
  exact ⟨(mul_div_cancel₀ _ ht.ne').symm,(mul_div_cancel₀ _ ht.ne').symm,rfl⟩

theorem zeroCase (p : Triple → ℝ) (sp : ∑ i, p i = 1) (hs : symmetric p)
    (l τ ρ : ℝ) (hl : 0 < l) (hu : 0 ≤ τ) :
    compatible p l τ ρ 0 ↔ mx p = 0 ∧ my p = 0 ∧ ∃ a b, allowed l ρ a b (mz p) := by
  constructor
  · rintro ⟨a,b,z,h,e⟩
    obtain ⟨u,v,w⟩ := (recover p sp hs 0 a b z).mp e
    rw [u,v,w,zero_mul,zero_mul]
    exact ⟨rfl,rfl,a,b,(cellTest hl le_rfl hu).mp h⟩
  rintro ⟨u,v,a,b,h⟩
  refine ⟨_,_,_,(cellTest hl le_rfl hu).mpr h,(recover p sp hs _ _ _ _).mpr ?_⟩
  simp [u,v]

/-- At zero there is always a symmetric choice of proxy means. -/
theorem eliminate {l ρ z : ℝ} (hl : 0 < l) (hu : l ≤ 1/2) (hr : 0 ≤ ρ) :
    (∃ a b, allowed l ρ a b z) ↔
    z ≤ 1 ∧ 2*l ≤ 1+z ∧ l^2 ≤ z+ρ ∧ z-ρ ≤ 1/4 := by
  constructor
  · rintro ⟨a,b,ha,hA,hb,hB,hc,h,g⟩
    rw [abs_le] at hc
    exact ⟨by linarith [abs_nonneg (a-b)], by linarith,
      by nlinarith [mul_le_mul ha hb hl.le (hl.le.trans ha)],
      by nlinarith [mul_le_mul hA hB (hl.le.trans hb) (by norm_num)]⟩
  rintro ⟨hz,h1,h2,h3⟩
  by_cases h : z-ρ ≤ l^2
  · exact ⟨l,l,le_rfl,hu,le_rfl,hu,abs_le.mpr ⟨by linarith,by linarith⟩,
      by linarith,by rw [sub_self,abs_zero]; linarith⟩
  have hz' : 0 ≤ z-ρ := by linarith [sq_nonneg l]
  let d := Real.sqrt (z-ρ)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd' : d^2 = z-ρ := Real.sq_sqrt hz'
  have lo : l ≤ d := by nlinarith
  have hi : d ≤ 1/2 := by nlinarith
  exact ⟨d,d,lo,hi,lo,hi,abs_le.mpr ⟨by nlinarith,by nlinarith⟩,
    by linarith,by rw [sub_self,abs_zero]; linarith⟩

/-- Transfer an upper confidence statement between two laws differing
only in the audited observations. The routine sample has arbitrary size. -/
def under (p : S → ℝ) (H : S → ℝ) (t : ℝ) :=
  ∑ i, if H i < t then p i else 0
def over (p : S → ℝ) (H : S → ℝ) (t h : ℝ) :=
  ∑ i, if h ≤ H i-t then p i else 0

theorem transfer (m : ℕ) (p : S → ℝ) (q q' : U → ℝ) (hp : ∀ i, 0 ≤ p i)
    (sp : ∑ i, p i = 1) (h : close m q q') (t d : ℝ)
    (H : S × (Fin m → U) → ℝ)
    (hc : under (joint p (iid m q')) H (t+d) ≤ 1/10) :
    13/20 ≤ over (joint p (iid m q)) H t d := by
  have e : 3/4 ≤ over (joint p (iid m q)) H t d + under (joint p (iid m q')) H (t+d) := by
    unfold close at h
    have k := mul_le_mul_of_nonneg_left h (show 0 ≤ ∑ i, p i by linarith)
    rw [sp,one_mul,one_mul] at k
    apply le_trans k
    unfold over under
    rw [← sum_add_distrib,Fintype.sum_prod_type]
    conv_lhs => rw [← one_mul (∑ x, min (iid m q x) (iid m q' x)),← sp,sum_mul]
    apply sum_le_sum
    intro x _
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    dsimp only [joint]
    by_cases b : d ≤ H (x,y)-t
    · simp only [ite_eq_left b,ite_eq_right (show ¬ H (x,y) < t+d by linarith),add_zero]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hp x)
    · simp only [ite_eq_right b,ite_eq_left (show H (x,y) < t+d by linarith),zero_add]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hp x)
  linarith

def gap (m : ℕ) (l τ ρ : ℝ) :=
  min (min τ (radius m τ)) (τ*ρ/l^2) / 16

/-- An honest upper limit must overestimate even on the independent
submodel. The bound is uniform over routine sample sizes, including zero. -/
theorem adaptation (n m : ℕ) (l τ ρ : ℝ) (hl : 0 < l) (hl' : l ≤ 1/8)
    (ht : 0 < τ) (hu : τ ≤ 1/2) (hc : 0 ≤ ρ) (H : Sample n m → ℝ)
    (hw : ∀ t a b z, model l τ ρ t a b z →
      under (joint (iid n (routine t a b z)) (iid m (audit t))) H t ≤ 1/10) :
    model l τ 0 (τ/2) (2*l) (2*l) ((2*l)^2) ∧
    13/20 ≤ over (joint (iid n (routine (τ/2) (2*l) (2*l) ((2*l)^2)))
      (iid m (audit (τ/2)))) H (τ/2) (gap m l τ ρ) := by
  let v := radius m τ
  obtain ⟨hv,hm⟩ := resolution m τ ht
  change 0 < v at hv
  let h := gap m l τ ρ
  let t := τ/2
  let b := 2*l*t/(t+h)
  have hp : 0 ≤ h := by unfold h gap; change 0 ≤ min (min τ v) (τ*ρ/l^2)/16; positivity
  have et : t = τ/2 := rfl
  have pt : 0 < t := by linarith
  have e : 16*h ≤ min (min τ v) (τ*ρ/l^2) := by
    change 16*(min (min τ v) (τ*ρ/l^2)/16) ≤ _
    linarith
  obtain ⟨⟨h1,h2⟩,h3⟩ := (show (16*h ≤ τ ∧ 16*h ≤ v) ∧ 16*h ≤ τ*ρ/l^2 by
    simpa only [le_min_iff] using e)
  have ht' : h ≤ t := by linarith
  have f : (t+h)*b = t*(2*l) := by
    unfold b
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  have lo : l ≤ b := (le_div_iff₀ (by positivity : 0 < t+h)).mpr (by nlinarith)
  have hi : b ≤ 2*l := (div_le_iff₀ (by positivity : 0 < t+h)).mpr (by nlinarith)
  let z := (2*l)^2
  have hz : z ≤ 1/16 := by unfold z; nlinarith
  have hzb : b^2 ≤ z := pow_le_pow_left₀ (hl.le.trans lo) hi 2
  have d : z-b^2 ≤ ρ := by
    apply le_of_mul_le_mul_left _ pt
    have k : t*(2*l-b) = h*b := by linarith
    calc
      t*(z-b^2) = t*(2*l-b)*(2*l+b) := by unfold z; ring
      _ = h*b*(2*l+b) := by rw [k]
      _ ≤ h*(2*l)*(4*l) := mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
      _ ≤ t*ρ := by rw [et]; linarith [(le_div_iff₀ (pow_pos hl 2)).mp h3]
  have pz : 0 ≤ z := sq_nonneg _
  have alt := hw (t+h) b b z (submodel hl (by linarith) (by linarith) lo
    (by linarith) pz hz (by rwa [abs_of_nonneg (sub_nonneg.mpr hzb)]))
  have eq : routine (t+h) b b z = routine t (2*l) (2*l) z := by
    funext o
    unfold routine
    rw [f]
  rw [eq] at alt
  have base := baseline pt.le (by linarith) (show 0 ≤ 2*l by positivity) (by linarith) pz hz
  have cl : close m (audit t) (audit (t+h)) := by
    refine near m _ _ v (auditBase pt.le (by linarith)) (auditTotal _) (auditTotal _) ?_ (by decide) hm
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [audit,bit,abs_le] <;> constructor <;> linarith
  refine ⟨submodel hl (by linarith) (by linarith) (by linarith) (by linarith) pz hz (by simp),?_⟩
  exact transfer m (iid n (routine t (2*l) (2*l) z)) _ _ (fun x => prod_nonneg fun i _ => le_trans (by norm_num : (0:ℝ) ≤ 1/16) (base (x i)))
    (by rw [total,routineTotal,one_pow]) cl t h H alt

theorem zeroTest (p : Triple → ℝ) (sp : ∑ i, p i = 1) (hs : symmetric p)
    (l τ ρ : ℝ) (hl : 0 < l) (hL : l ≤ 1/2) (ht : 0 ≤ τ) (hr : 0 ≤ ρ) :
    compatible p l τ ρ 0 ↔ mx p = 0 ∧ my p = 0 ∧ mz p ≤ 1 ∧
      2*l ≤ 1+mz p ∧ l^2 ≤ mz p+ρ ∧ mz p-ρ ≤ 1/4 := by
  rw [zeroCase p sp hs l τ ρ hl ht,eliminate hl hL hr]
#print axioms zeroTest
#print axioms positiveCase
#print axioms zeroCase
#print axioms eliminate
#print axioms adaptation
end Boundless.Curated.CS_H_CI_0051.Identification
