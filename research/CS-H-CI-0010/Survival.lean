import Mathlib.Analysis.Real.Sqrt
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
end
end Clip

namespace Clip
open Real
noncomputable section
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

end
end Clip
-- Bin Huang, ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Survival
open Clip
noncomputable section
variable {Ω : Type} [Fintype Ω] {n : ℕ}
def adaptiveMean (r : ℝ) (Z : Ω → ℝ) (x : Fin n → Ω) :=
  if (n:ℝ)*r ≤ 1 then 0 else freq Z x
theorem bound (p Z : Ω → ℝ) (_hp : ∀ o, 0 ≤ p o) (one : ∑ o, p o = 1)
    (t r : ℝ) (ht : |t| ≤ 1) (hr : 0 < r) (avg : ∑ o, p o * Z o = t)
    (v : ∑ o, p o * (Z o)^2 ≤ 4/r) (hn : 0 < n) :
    err (draws n p) (adaptiveMean r Z) t ≤ 4*rate n r := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have dn := mul_pos np hr
  by_cases k : (n:ℝ)*r ≤ 1
  · have norm : ∑ x, draws n p x = 1 := by
      simpa only [draws,one,Finset.prod_const_one] using
        (Fintype.prod_sum (κ:=fun _ : Fin n => Ω) (fun _ => p)).symm
    have a : 1 ≤ 1/((n:ℝ)*r) := (le_div_iff₀ dn).mpr (by linarith)
    simp only [err,adaptiveMean,k,ite_true,zero_sub,neg_sq,← Finset.sum_mul,norm,rate,min_eq_left a]
    obtain ⟨l,u⟩ := abs_le.mp ht
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
  have a : 1/((n:ℝ)*r) ≤ 1 := (div_le_iff₀ dn).mpr (by linarith)
  let f := fun o => Z o-t
  have zero : ∑ o, p o * f o = 0 := by
    simp only [f,mul_sub,Finset.sum_sub_distrib,avg,← Finset.sum_mul,one,one_mul,sub_self]
  have var : ∑ o, p o * (f o)^2 ≤ 4/r := by
    have eq (o : Ω) : p o * (f o)^2 = p o*(Z o)^2-p o*Z o*(2*t)+p o*t^2 := by
      unfold f;ring
    simp_rw [eq]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,avg,one]
    nlinarith [sq_nonneg t]
  have e (x : Fin n → Ω) : freq Z x-t = (∑ i, f (x i))/n := by
    simp only [freq,f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  simp only [err,adaptiveMean,k,ite_false,rate,min_eq_right a,e]
  rw [show 4*(1/((n:ℝ)*r)) = (4/r)/n by field_simp]
  refine averageRisk (draws n p) n hn (fun x i => f (x i)) (4/r) ?_ ?_
  · intro i
    simpa only [sq] using (moment2 p f one zero i i).le.trans (by simp;exact var)
  · intro i j hij
    simpa only [ite_eq_right hij] using moment2 p f one zero i j
end
end Survival
namespace Survival
open Clip
noncomputable section
inductive Endpoint | rmst | surv | cif
abbrev Path := Bool × ℝ × Bool
abbrev Record := Bool × ℝ × Option Bool
def duration (z : Path) := min z.2.1 1
def visible (z : Path) : Record :=
  (z.1,duration z,if z.2.1 ≤ 1 then some z.2.2 else none)
def observe (z : Path) (c : ℝ) : Record :=
  if duration z ≤ c then visible z else (z.1,c,none)
def value (e : Endpoint) (o : Record) : ℝ :=
  match e with
  | .rmst => o.2.1
  | .surv => if o.2.2 = none then 1 else 0
  | .cif => if o.2.2 = some true then 1 else 0
def signed (e : Endpoint) (o : Record) :=
  (if o.1 then (2:ℝ) else -2)*value e o
def weighted (e : Endpoint) (G : Bool → ℝ → ℝ) (o : Record) :=
  if o.2.1 < 1 ∧ o.2.2 = none then 0 else signed e o / G o.1 o.2.1
lemma reveal (e : Endpoint) (G : Bool → ℝ → ℝ) (z : Path) (c : ℝ) :
    weighted e G (observe z c) =
    if duration z ≤ c then signed e (visible z) / G z.1 (duration z) else 0 := by
  unfold observe weighted
  split
  · have h : ¬ ((visible z).2.1 < 1 ∧ (visible z).2.2 = none) := by
      simp [visible,duration];intro a;linarith
    rw [ite_eq_right h];rfl
  · rename_i h
    have a : c < 1 := lt_of_lt_of_le (lt_of_not_ge h) (min_le_right _ _)
    simp [a]
lemma unit (e : Endpoint) (z : Path) (hz : 0 ≤ z.2.1) :
    0 ≤ value e (visible z) ∧ value e (visible z) ≤ 1 := by
  have b : 0 ≤ duration z ∧ duration z ≤ 1 :=
    ⟨le_min hz zero_le_one,min_le_right _ _⟩
  have h : 0 ≤ value e (visible z) ∧ value e (visible z) ≤ 1 := by
    cases e
    · exact b
    · simp only [value];split <;> norm_num
    · simp only [value];split <;> norm_num
  exact h
lemma bounded (e : Endpoint) (z : Path) (hz : 0 ≤ z.2.1) :
    (signed e (visible z))^2 ≤ 4 := by
  have h := unit e z hz
  unfold signed
  split <;> nlinarith [h.1,h.2,mul_nonneg h.1 (sub_nonneg.mpr h.2)]
variable {Ω : Type} [Fintype Ω]
structure Model (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  path : Ω → Path
  censor : Ω → ℝ
  nn : ∀ i, 0 ≤ p i
  one : ∑ i, p i = 1
  time : ∀ i, 0 ≤ (path i).2.1
  nonneg : ∀ i, 0 ≤ censor i
  fair : ∑ i, p i * (if (path i).1 then 1 else 0) = 1/2
def calibrated (M : Model Ω) (G : Bool → ℝ → ℝ) (r : ℝ) :=
  (∀ i, r ≤ G (M.path i).1 (duration (M.path i))) ∧
  ∀ f : Path → ℝ, (∑ i, M.p i * (if duration (M.path i) ≤ M.censor i then f (M.path i) else 0)) =
    ∑ i, M.p i * (G (M.path i).1 (duration (M.path i)) * f (M.path i))
def target (M : Model Ω) (e : Endpoint) := ∑ i, M.p i * signed e (visible (M.path i))
def data (M : Model Ω) (i : Ω) := observe (M.path i) (M.censor i)
end
end Survival
namespace Survival
open Clip
noncomputable section
variable {Ω : Type} [Fintype Ω]
lemma targetBound (M : Model Ω) (e : Endpoint) : |target M e| ≤ 1 := by
  let a := fun i => if (M.path i).1 then (1:ℝ) else 0
  have k (i : Ω) : 2*a i-2 ≤ signed e (visible (M.path i)) ∧
      signed e (visible (M.path i)) ≤ 2*a i := by
    have b := unit e (M.path i) (M.time i)
    unfold signed a
    change 2*(if (M.path i).1 then (1:ℝ) else 0)-2 ≤ (if (M.path i).1 then 2 else -2)*value e (visible (M.path i)) ∧ (if (M.path i).1 then 2 else -2)*value e (visible (M.path i)) ≤ 2*(if (M.path i).1 then 1 else 0)
    split <;> constructor <;> linarith [b.1,b.2]
  have l := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (k i).1 (M.nn i)
  have u := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (k i).2 (M.nn i)
  have eq : ∑ i, M.p i * (2*a i) = 1 := by
    simp_rw [mul_comm (2:ℝ),← mul_assoc,← Finset.sum_mul]
    unfold a
    rw [M.fair];norm_num
  simp only [mul_sub,Finset.sum_sub_distrib,eq,← Finset.sum_mul,M.one] at l
  rw [eq] at u
  unfold target
  rw [abs_le]
  exact ⟨by linarith,u⟩
def risk (M : Model Ω) (e : Endpoint) (n : ℕ) (g : (Fin n → Record) → ℝ) :=
  err (draws n M.p) (fun x => g (data M ∘ x)) (target M e)
theorem upper (M : Model Ω) (e : Endpoint) (n : ℕ) (hn : 0 < n)
    (G : Bool → ℝ → ℝ) (r : ℝ) (hr : 0 < r) (h : calibrated M G r) :
    risk M e n (adaptiveMean r (weighted e G)) ≤ 4*rate n r := by
  have gp (i : Ω) := hr.trans_le (h.1 i)
  apply bound M.p (weighted e G ∘ data M) M.nn M.one _ _ (targetBound M e) hr _ _ hn
  · simp only [Function.comp_apply,data,reveal]
    rw [h.2 (fun z => signed e (visible z) / G z.1 (duration z))]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_div_cancel₀ _ (gp i).ne']
  · simp only [Function.comp_apply,data,reveal,ite_pow,zero_pow (by decide : 2 ≠ 0)]
    rw [h.2 (fun z => (signed e (visible z) / G z.1 (duration z))^2)]
    calc
      _ ≤ ∑ i, M.p i * (4/r) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (M.nn i)
        rw [div_pow,← mul_div_assoc, sq (G _ _), mul_div_mul_left _ _ (gp i).ne']
        exact div_le_div₀ (by norm_num) (bounded e _ (M.time i)) hr (h.1 i)
      _ = _ := by rw [← Finset.sum_mul,M.one,one_mul]
end
end Survival

namespace Survival
open Clip
noncomputable section
variable {Ω B : Type} [Fintype Ω] [Fintype B] [DecidableEq B]
lemma hide (p : Ω → ℝ) (q : B → ℝ) (f : Ω → B)
    (h : ∀ b, ∑ x, (if f x = b then p x else 0) = q b)
    (n : ℕ) (L : (Fin n → B) → ℝ) :
    ∑ x, draws n p x * L (f ∘ x) = ∑ y, draws n q y * L y := by
  classical
  have eq (y : Fin n → B) : draws n q y =
      ∑ x : Fin n → Ω, if f ∘ x = y then draws n p x else 0 := by
    let a := fun i x => if f x = y i then p x else 0
    have k (i : Fin n) : q (y i) = ∑ x, a i x := (h _).symm
    unfold draws
    simp_rw [k]
    rw [Fintype.prod_sum (κ:=fun _ : Fin n => Ω) a]
    apply Finset.sum_congr rfl
    intro x _
    split
    · rename_i e
      subst y
      simp [a]
    · rename_i e
      obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a,show f (x i) ≠ y i from hi])
  simp_rw [eq,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun (y : Fin n → B) (x : Fin n → Ω) => (if f ∘ x = y then draws n p x else 0)*L y)]
  simp
end
end Survival
namespace Survival
open Clip
noncomputable section
abbrev Atom := Bool × Bool × Bool
def life (i : Atom) : Path := (i.1,if i.2.2 then 1/2 else 2,true)
def stop (i : Atom) : ℝ := if i.2.1 then 1 else 0
def law (r u : ℝ) (i : Atom) :=
  (if i.2.1 then r else 1-r) *
  (if i.1 then (if i.2.2 then 1/2+u else 1/2-u) else 1/2)/2
def mask (i : Atom) : Atom := (i.1,i.2.1,i.2.1 && i.2.2)
def recode (i : Atom) := observe (life i) (stop i)
def seen (r u : ℝ) (i : Atom) :=
  if i.2.1 then law r u i else if i.2.2 then 0 else (1-r)/2
lemma push (r u : ℝ) (b : Atom) :
    ∑ x, (if mask x = b then law r u x else 0) = seen r u b := by
  rcases b with ⟨a,c,y⟩
  cases a <;> cases c <;> cases y <;>
    norm_num [Fintype.sum_prod_type,mask,law,seen] <;> ring
lemma same : recode ∘ mask = recode := by
  funext i
  rcases i with ⟨a,c,y⟩
  cases a <;> cases c <;> cases y <;>
    norm_num [recode,mask,life,stop,observe,duration,min_def]
structure Valid (r u : ℝ) : Prop where
  lo : 0 < r
  hi : r ≤ 1
  dn : 0 ≤ u
  up : u ≤ 1/4
variable {r u : ℝ}
def exampleLaw (h : Valid r u) : Model Atom where
  p := law r u
  path := life
  censor := stop
  nn i := by
    unfold law
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg
    · split <;> linarith [h.lo,h.hi]
    · split
      · split <;> linarith [h.dn,h.up]
      · norm_num
  one := by simp [Fintype.sum_prod_type,law];ring
  time i := by simp only [life];split <;> norm_num
  nonneg i := by unfold stop;split <;> norm_num
  fair := by simp [Fintype.sum_prod_type,life,law];ring
theorem calibration (h : Valid r u) : calibrated (exampleLaw h) (fun _ _ => r) r := by
  refine ⟨fun _ => le_rfl,?_⟩
  intro f
  norm_num [exampleLaw,law,life,stop,duration,Fintype.sum_prod_type,min_def]
  ring
def delta (e : Endpoint) (u : ℝ) := match e with
  | .rmst => -u/2
  | .surv => -u
  | .cif => u
theorem effect (h : Valid r u) (e : Endpoint) : target (exampleLaw h) e = delta e u := by
  cases e <;> norm_num [target,exampleLaw,law,life,visible,duration,signed,value,delta,
    Fintype.sum_prod_type,min_def] <;> ring
theorem observed (h : Valid r u) (e : Endpoint) (n : ℕ) (g : (Fin n → Record) → ℝ) :
    risk (exampleLaw h) e n g =
    err (draws n (seen r u)) (fun x => g (recode ∘ x)) (delta e u) := by
  unfold risk
  rw [effect]
  have z := hide (law r u) (seen r u) mask (push r u) n
    (fun x => (g (recode ∘ x)-delta e u)^2)
  simp only [← Function.comp_assoc,same] at z
  exact z
end
end Survival
namespace Survival
open Clip Real
variable {r u : ℝ}
lemma seenLaw (h : Valid r u) :
    (∀ i, 0 ≤ seen r u i) ∧ ∑ i, seen r u i = 1 := by
  constructor
  · intro i
    unfold seen
    split
    · exact (exampleLaw h).nn i
    · split <;> linarith [h.hi]
  · simp [seen,law,Fintype.sum_prod_type];ring
lemma close (h : Valid r u) : 1-r*u^2 ≤ affinity (seen r 0) (seen r u) := by
  have base : Valid r 0 := ⟨h.lo,h.hi,le_rfl,by norm_num⟩
  let b := fun i : Atom => if i.1 && i.2.1 then r*u^2 else 0
  have k (i : Atom) : seen r 0 i + seen r u i - 2*(√(seen r 0 i)*√(seen r u i)) ≤ b i := by
    by_cases e : (i.1 && i.2.1) = true
    · have v := Bool.and_eq_true_iff.mp e
      rw [← mul_assoc]
      apply cell _ _ _ _ ((seenLaw h).1 i)
      · simp [seen,law,b,v.1,v.2];split <;> apply le_of_eq <;> ring
      · simp [seen,law,v.1,v.2];have := h.lo;positivity
    · have eq : seen r u i = seen r 0 i := by
        rcases i with ⟨a,c,y⟩
        cases a <;> cases c <;> simp_all only [Bool.and_true,Bool.false_and,
          Bool.true_and,seen,law,ite_true,Bool.false_eq_true,ite_false,not_true_eq_false]
      rw [eq,Real.mul_self_sqrt ((seenLaw base).1 i)]
      unfold b;rw [ite_eq_right_of_eq_false _ _ (eq_false e)];linarith
  have s := Finset.sum_le_sum (s:=Finset.univ) fun i _ => k i
  have t : ∑ i, b i = 2*(r*u^2) := by simp [b,Fintype.sum_prod_type];ring
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    (seenLaw base).2,(seenLaw h).2,t] at s
  unfold affinity
  linarith
theorem tensor (h : Valid r u) (n : ℕ) (budget : (n:ℝ)*r*u^2 ≤ 1/4) :
    3/4 ≤ affinity (draws n (seen r 0)) (draws n (seen r u)) := by
  have base : Valid r 0 := ⟨h.lo,h.hi,le_rfl,by norm_num⟩
  have aux (p : Atom → ℝ) (hp : ∀ i, 0 ≤ p i) (x : Fin n → Atom) :
      √(draws n p x) = ∏ i, √(p (x i)) := by
    unfold draws
    rw [Real.sqrt_prod]
    exact fun i _ => hp _
  let a := affinity (seen r 0) (seen r u)
  have eq : affinity (draws n (seen r 0)) (draws n (seen r u)) = a^n := by
    unfold a affinity
    simp only [aux _ (seenLaw base).1,aux _ (seenLaw h).1,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Atom) (fun _ i => √(seen r 0 i)*√(seen r u i))]
    simp
  rw [eq]
  have nn : 0 ≤ a := Finset.sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have lo : 1-r*u^2 ≤ a := close h
  have z := one_add_mul_le_pow (show (-2:ℝ) ≤ a-1 by linarith) n
  rw [show 1+(a-1) = a by ring] at z
  nlinarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) n)]
end Survival
namespace Survival
open Clip Real
noncomputable section
theorem lower (e : Endpoint) (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) (hu : r ≤ 1)
    (g : (Fin n → Record) → ℝ) :
    ∃ M : Model Atom, calibrated M (fun _ _ => r) r ∧ rate n r/512 ≤ risk M e n g := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  let u := √(rate n r)/4
  have ru : u^2 = rate n r/16 := by
    unfold u
    rw [div_pow,sq_sqrt (show 0 ≤ rate n r from le_min zero_le_one (by positivity))]
    norm_num
  have a : Valid r 0 := ⟨hr,hu,le_rfl,by norm_num⟩
  have b : Valid r u := ⟨hr,hu,by unfold u;positivity,by
    nlinarith [show rate n r ≤ 1 from min_le_left _ _]⟩
  have k : (n:ℝ)*r*rate n r ≤ 1 :=
    (le_div_iff₀ (mul_pos np hr)).mp (min_le_right _ _) |>.trans_eq rfl |>.trans' (le_of_eq (mul_comm _ _))
  have aff := tensor b n (by rw [ru];linarith)
  have norm (v : ℝ) (h : Valid r v) : ∑ x, draws n (seen r v) x = 1 := by
    simpa only [draws,(seenLaw h).2,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Atom) (fun _ => seen r v)).symm
  have z := two _ _ (fun x => g (recode ∘ x)) (delta e 0) (delta e u)
    (fun x => Finset.prod_nonneg fun i _ => (seenLaw a).1 (x i))
    (fun x => Finset.prod_nonneg fun i _ => (seenLaw b).1 (x i)) (norm 0 a) (norm u b) aff
  have small : rate n r/512 ≤ (delta e u-delta e 0)^2/8 := by
    cases e <;> simp only [delta] <;> nlinarith [sq_nonneg u]
  rcases le_max_iff.mp (small.trans z) with l|q
  · exact ⟨_,calibration a,by rw [observed];exact l⟩
  · exact ⟨_,calibration b,by rw [observed];exact q⟩
def weight (r : ℝ) (o : Record) :=
  if o.2.1 < 1 ∧ o.2.2 = none then 0 else 1/r
theorem variance (r : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
    ∃ M : Model Atom, calibrated M (fun _ _ => r) r ∧
    (∑ i, M.p i * weight r (data M i)) = 1 ∧
    (∑ i, M.p i * (weight r (data M i)-1)^2) = 1/r-1 := by
  have a : Valid r 0 := ⟨hr,hu,le_rfl,by norm_num⟩
  refine ⟨_,calibration a,?_,?_⟩ <;>
    norm_num [data,observe,visible,weight,duration,exampleLaw,stop,life,law,min_def,
      Fintype.sum_prod_type] <;> field_simp <;> ring
end
end Survival
namespace Survival
noncomputable section
def ipcw (G : Bool → ℝ → ℝ) (o : Record) :=
  if o.2.1 < 1 ∧ o.2.2 = none then 0 else 1/G o.1 o.2.1
lemma access (G : Bool → ℝ → ℝ) (z : Path) (c : ℝ) :
    ipcw G (observe z c) =
    if duration z ≤ c then 1/G z.1 (duration z) else 0 := by
  unfold observe ipcw
  split
  · have h : ¬ ((visible z).2.1 < 1 ∧ (visible z).2.2 = none) := by
      simp [visible,duration];intro a;linarith
    rw [ite_eq_right h];rfl
  · rename_i h
    have a : c < 1 := lt_of_not_ge h |>.trans_le (min_le_right _ _)
    simp [a]
variable {Ω : Type} [Fintype Ω]
theorem ceiling (M : Model Ω) (G : Bool → ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (h : calibrated M G r) :
    (∑ i, M.p i * ipcw G (data M i)) = 1 ∧
    (∑ i, M.p i * (ipcw G (data M i)-1)^2) =
      (∑ i, M.p i * (1/G (M.path i).1 (duration (M.path i)))) - 1 ∧
    (∑ i, M.p i * (ipcw G (data M i)-1)^2) ≤ 1/r-1 := by
  have gp (i : Ω) := hr.trans_le (h.1 i)
  have m : (∑ i, M.p i * ipcw G (data M i)) = 1 := by
    simp only [data,access]
    rw [h.2 (fun z => 1/G z.1 (duration z)),← M.one]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_div_cancel₀ _ (gp i).ne',M.one,mul_one]
  have s : (∑ i, M.p i * (ipcw G (data M i))^2) =
      ∑ i, M.p i * (1/G (M.path i).1 (duration (M.path i))) := by
    simp only [data,access,ite_pow,zero_pow (by decide : 2 ≠ 0)]
    rw [h.2 (fun z => (1/G z.1 (duration z))^2)]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow,← mul_div_assoc,sq (G _ _),mul_div_mul_left _ _ (gp i).ne',one_pow]
  have eq (i : Ω) : M.p i * (ipcw G (data M i)-1)^2 =
      M.p i * (ipcw G (data M i))^2 - M.p i * ipcw G (data M i)*2 + M.p i := by ring
  refine ⟨m,?_⟩
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,m,s,M.one]
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hr (h.1 i)) (M.nn i)
  rw [← Finset.sum_mul,M.one] at b
  constructor <;> linarith
end
end Survival
#print axioms Survival.upper
#print axioms Survival.lower
#print axioms Survival.variance
#print axioms Survival.ceiling
