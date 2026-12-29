import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! CS-J-FAIR-0028, Fair OP-D3. Exact simultaneous power of anytime audits
for a directional gap between paired group scores.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0028
open MeasureTheory
abbrev UnitScore := Set.Icc (0 : ℝ) 1
abbrev PairScore := UnitScore × UnitScore
abbrev Profile := ℕ → UnitScore
abbrev Hist (A : Type) (n : ℕ) := Fin n → A
abbrev Rule (A : Type) := (n : ℕ) → Hist A n → ℝ

-- Newest observation first. A rule gives the cumulative rejection probability.
def push {A : Type} {n : ℕ} (a : A) (x : Hist A n) : Hist A (n+1) := Fin.cons a x
def past {A : Type} {n : ℕ} (x : Hist A (n+1)) : Hist A n := fun i => x i.succ
def valid {A : Type} (r : Rule A) : Prop :=
  (∀ n x, r n x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ n x a, r n x ≤ r (n+1) (push a x)

def z (x : PairScore) : ℝ := (1 + x.1.val - x.2.val) / 2
def mix (p a b : ℝ) : ℝ := (1-p)*a + p*b

-- The two directions encode null upper and alternative lower bounds.
def cmp (upper : Bool) (a b : ℝ) : Prop := if upper then a ≤ b else b ≤ a
def payoff {n : ℕ} (f : Hist PairScore n → ℝ) : Prop :=
  Measurable f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1

-- Conditional mean bounds in integral form. Equal payoffs impose the
-- history marginal. Zero lower payoff tests the mean against past events.
def law (upper : Bool) (p : Profile) :
    (n : ℕ) → Measure (Hist PairScore n) → Prop
  | 0, μ => IsProbabilityMeasure μ
  | n+1, μ => IsProbabilityMeasure μ ∧ ∃ ν, law upper p n ν ∧
      ∀ f g : Hist PairScore n → ℝ, payoff f → payoff g → f ≤ g →
        cmp upper (∫ x, mix (z (x 0)) (f (past x)) (g (past x)) ∂μ)
          (mix (p n).val (∫ y, f y ∂ν) (∫ y, g y ∂ν))

-- The target may specify different power requirements at every deadline
-- and every alternative profile, all for the same audit.
def attainable (p : Profile) (α : ℝ) (target : ℕ → Profile → ℝ) : Prop :=
  ∃ r : Rule PairScore, valid r ∧ (∀ n, Measurable (r n)) ∧
    (∀ n μ, law true p n μ → (∫ x, r n x ∂μ) ≤ α) ∧
    ∀ n q, p ≤ q → ∀ μ, law false q n μ → target n q ≤ ∫ x, r n x ∂μ

-- Binary reference experiment with independent, possibly unequal rates.
def coin (p : Profile) : (n : ℕ) → (Hist Bool n → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n+1, f => mix (p n).val
      (coin p n fun x => f (push false x)) (coin p n fun x => f (push true x))

def binary (p : Profile) (α : ℝ) (target : ℕ → Profile → ℝ) : Prop :=
  ∃ r : Rule Bool, valid r ∧ (∀ n, coin p n (r n) ≤ α) ∧
    ∀ n q, p ≤ q → target n q ≤ coin q n (r n)

-- For a specified power β, the least feasible n is the sample requirement.
def deadline (p q : Profile) (α β : ℝ) (n : ℕ) : Prop :=
  ∃ r : Rule PairScore, valid r ∧ (∀ i, Measurable (r i)) ∧
    (∀ i μ, law true p i μ → (∫ x, r i x ∂μ) ≤ α) ∧
    ∀ μ, law false q n μ → β ≤ ∫ x, r n x ∂μ

def finiteTest (p q : Profile) (α β : ℝ) (n : ℕ) : Prop :=
  ∃ f : Hist Bool n → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
    coin p n f ≤ α ∧ β ≤ coin q n f

def OpenProblem : Prop :=
  ∀ p : Profile, ∀ α ∈ Set.Icc (0 : ℝ) 1,
    (∀ target : ℕ → Profile → ℝ, attainable p α target ↔ binary p α target) ∧
    (∀ q : Profile, p ≤ q → ∀ β : ℝ, ∀ n : ℕ,
      deadline p q α β n ↔ finiteTest p q α β n)

end Boundless.Curated.CS_J_FAIR_0028

/- CS-J-FAIR-0028. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0028
namespace Proof
open MeasureTheory
variable {n : ℕ}

theorem mixDiag (p a : ℝ) : mix p a a = a := by unfold mix; ring

theorem mixLe {a b c d : ℝ} (p : UnitScore) (h : a ≤ c) (k : b ≤ d) :
    mix p.val a b ≤ mix p.val c d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr p.property.2))
    (mul_le_mul_of_nonneg_left k p.property.1)

theorem mixIn {a b : ℝ} (p : UnitScore) (h : a ∈ Set.Icc (0 : ℝ) 1)
    (k : b ∈ Set.Icc (0 : ℝ) 1) : mix p.val a b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(mixDiag p 0).symm.le.trans (mixLe p h.1 k.1),(mixLe p h.2 k.2).trans (mixDiag p 1).le⟩

abbrev Tab (n : ℕ) := Hist Bool n → ℝ
def cut (b : Bool) (f : Tab (n+1)) : Tab n := fun x => f (push b x)
def ordered : (n : ℕ) → Tab n → Prop
  | 0, _ => ∀ x y : Hist Bool 0, x = y
  | n+1, f => cut false f ≤ cut true f ∧ ∀ b, ordered n (cut b f)

theorem coinLe (p : Profile) {f g : Tab n} (h : f ≤ g) : coin p n f ≤ coin p n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [coin,coin]
    exact mixLe (p n) (ih fun x => h (push false x)) (ih fun x => h (push true x))

theorem coinMix (p : Profile) (a : ℝ) (f g : Tab n) :
    coin p n (fun x => mix a (f x) (g x)) = mix a (coin p n f) (coin p n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [coin,ih]
    unfold mix
    ring

-- Replace an inverted adjacent pair by its common null-weighted mean.
def pool (p : UnitScore) (b : Bool) (a c : ℝ) : ℝ :=
  if b then max c (mix p.val a c) else min a (mix p.val a c)

theorem poolLe (p : UnitScore) (b : Bool) {a c d e : ℝ} (h : a ≤ d) (k : c ≤ e) :
    pool p b a c ≤ pool p b d e := by
  cases b
  · exact min_le_min h (mixLe p h k)
  · exact max_le_max k (mixLe p h k)

theorem poolDiag (p : UnitScore) (b : Bool) (a : ℝ) : pool p b a a = a := by
  simp [pool,mixDiag]

theorem poolCoin (p q : UnitScore) (a c : ℝ) (h : p ≤ q) :
    mix q.val a c ≤ mix q.val (pool p false a c) (pool p true a c) ∧
    mix p.val (pool p false a c) (pool p true a c) = mix p.val a c := by
  change p.val ≤ q.val at h
  simp only [pool,Bool.false_eq_true,↓reduceIte]
  rcases le_total a c with ac|ca
  · have l := (mixDiag p a).symm.le.trans (mixLe p le_rfl ac)
    have r := (mixLe p ac le_rfl).trans (mixDiag p c).le
    rw [min_eq_left l,max_eq_left r]
    exact ⟨le_rfl,rfl⟩
  · have l := (mixDiag p c).symm.le.trans (mixLe p ca le_rfl)
    have r := (mixLe p le_rfl ca).trans (mixDiag p a).le
    rw [min_eq_right r,max_eq_right l,mixDiag,mixDiag]
    exact ⟨by unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ca)],rfl⟩

def pooled (p : UnitScore) (f : Tab (n+1)) (b : Bool) : Tab n :=
  fun x => pool p b (cut false f x) (cut true f x)
def iron (p : Profile) : (n : ℕ) → Tab n → Tab n
  | 0, f => f
  | n+1, f => fun x => iron p n (pooled (p n) f (x 0)) (past x)

theorem decomp {A : Type} (x : Hist A (n+1)) : push (x 0) (past x) = x :=
  Fin.cons_self_tail x
@[simp] theorem pastPush {A : Type} (a : A) (x : Hist A n) : past (push a x) = x := by
  funext i
  simp [past,push]
@[simp] theorem headPush {A : Type} (a : A) (x : Hist A n) : push a x 0 = a := Fin.cons_zero _ _
theorem ironCut (p : Profile) (f : Tab (n+1)) (b : Bool) :
    cut b (iron p (n+1) f) = iron p n (pooled (p n) f b) := by
  funext x
  simp [cut,iron]

theorem ironLe (p : Profile) {f g : Tab n} (h : f ≤ g) : iron p n f ≤ iron p n g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    rw [iron,iron]
    exact ih (fun y => poolLe _ _ (h (push false y)) (h (push true y))) _

theorem ironOrdered (p : Profile) (f : Tab n) : ordered n (iron p n f) := by
  induction n with
  | zero => exact fun x y => Subsingleton.elim x y
  | succ n ih =>
    rw [ordered,ironCut,ironCut]
    refine ⟨ironLe p (fun x => ?_),fun b => ?_⟩
    · exact (min_le_right _ _).trans (le_max_right _ _)
    · rw [ironCut]; exact ih _

theorem ironValid (p : Profile) {r : Rule Bool} (hr : valid r) :
    valid (fun n => iron p n (r n)) := by
  have const (n : ℕ) (a : ℝ) : iron p n (fun _ => a) = fun _ => a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      have eq (b : Bool) : pooled (n:=n) (p n) (fun _ => a) b = fun _ => a := funext fun _ => poolDiag _ _ _
      simp only [iron,eq,ih]
  constructor
  · intro n x
    have hlo : (fun _ => (0 : ℝ)) ≤ r n := fun y => (hr.1 n y).1
    have hhi : r n ≤ (fun _ => (1 : ℝ)) := fun y => (hr.1 n y).2
    exact ⟨by simpa only [const] using ironLe p hlo x,by simpa only [const] using ironLe p hhi x⟩
  · intro n x a
    change iron p n _ x ≤ cut a (iron p (n+1) _) x
    rw [ironCut]
    refine ironLe p (fun y => ?_) x
    exact (poolDiag (p n) a (r n y)).symm.le.trans
      (poolLe _ _ (hr.2 n y false) (hr.2 n y true))
theorem ironPower (p q : Profile) (h : p ≤ q) (f : Tab n) :
    coin q n f ≤ coin q n (iron p n f) ∧ coin p n (iron p n f) = coin p n f := by
  induction n with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ n ih =>
    have step (r : Profile) (g : Tab (n+1)) :
        coin r (n+1) g = coin r n (fun x => mix (r n) (cut false g x) (cut true g x)) :=
      (coinMix r _ _ _).symm
    constructor
    · rw [step,coin]
      refine le_trans (coinLe q (g:=fun x => mix (q n) (pooled (p n) f false x)
        (pooled (p n) f true x)) (fun x => (poolCoin _ _ _ _ (h n)).1)) ?_
      rw [coinMix]
      change _ ≤ mix _ (coin q n (cut false (iron p (n+1) f))) (coin q n (cut true (iron p (n+1) f)))
      rw [ironCut,ironCut]
      exact mixLe (q n) (ih _).1 (ih _).1
    · rw [step,step]
      simp only [ironCut]
      rw [coinMix,(ih _).2,(ih _).2,← coinMix]
      exact congrArg (coin p n) (funext fun x => (poolCoin (p n) (p n) _ _ le_rfl).2)

theorem zIn (x : PairScore) : z x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold z
  constructor <;> linarith [x.1.property.1,x.1.property.2,x.2.property.1,x.2.property.2]

theorem payMix {f g : Hist PairScore n → ℝ} (hf : payoff f) (hg : payoff g) :
    payoff (n:=n+1) (fun x => mix (z (x 0)) (f (past x)) (g (past x))) := by
  have h : Measurable (past (A:=PairScore) (n:=n)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ)
  have hz : Measurable (fun x : Hist PairScore (n+1) => z (x 0)) := by
    have h0 : Measurable (fun x : Hist PairScore (n+1) => x 0) := measurable_pi_apply _
    exact ((measurable_const.add h0.fst.subtype_coe).sub h0.snd.subtype_coe).div_const _
  exact ⟨((measurable_const.sub hz).mul (hf.1.comp h)).add (hz.mul (hg.1.comp h)),
    fun x => mixIn ⟨_,zIn (x 0)⟩ (hf.2 _) (hg.2 _)⟩

def extend : (n : ℕ) → Tab n → Hist PairScore n → ℝ
  | 0, f, _ => f Fin.elim0
  | n+1, f, x => mix (z (x 0))
      (extend n (cut false f) (past x)) (extend n (cut true f) (past x))

theorem extPay {f : Tab n} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : payoff (extend n f) := by
  induction n with
  | zero => exact ⟨measurable_const,fun _ => hf _⟩
  | succ n ih =>
    exact payMix (ih (f:=cut false f) fun x => hf _) (ih (f:=cut true f) fun x => hf _)

theorem extLe {f g : Tab n} (h : f ≤ g) : extend n f ≤ extend n g := by
  induction n with
  | zero => exact fun _ => h _
  | succ n ih =>
    intro x
    exact mixLe ⟨_,zIn (x 0)⟩ (ih (f:=cut false f) (g:=cut false g) (fun y => h _) _)
      (ih (f:=cut true f) (g:=cut true g) (fun y => h _) _)

theorem extValid {r : Rule Bool} (h : valid r) : valid (fun n => extend n (r n)) := by
  refine ⟨fun n => (extPay (h.1 n)).2,?_⟩
  intro n x a
  have l (b : Bool) : r n ≤ cut b (r (n+1)) := fun y => h.2 n y b
  simp only [extend,headPush,pastPush]
  exact (mixDiag (z a) _).symm.le.trans
    (mixLe ⟨_,zIn a⟩ (extLe (l false) x) (extLe (l true) x))

theorem extBound (u : Bool) (p : Profile) {μ : Measure (Hist PairScore n)}
    (hm : law u p n μ) {f : Tab n} (ho : ordered n f)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    cmp u (∫ x, extend n f x ∂μ) (coin p n f) := by
  induction n with
  | zero =>
    have : IsProbabilityMeasure μ := hm
    simp [coin,extend,cmp]
  | succ n ih =>
    rw [law] at hm
    obtain ⟨_,ν,hν,step⟩ := hm
    rw [ordered] at ho
    have b (i : Bool) (x : Hist Bool n) : cut i f x ∈ Set.Icc (0 : ℝ) 1 := hf _
    have one := step _ _ (extPay (b false)) (extPay (b true)) (extLe ho.1)
    have lo := ih hν (ho.2 false) (b false)
    have hi := ih hν (ho.2 true) (b true)
    cases u
    · exact le_trans (mixLe (p n) lo hi) one
    · exact le_trans one (mixLe (p n) lo hi)

theorem implement {p : Profile} {α : ℝ} {target : ℕ → Profile → ℝ}
    (h : binary p α target) : attainable p α target := by
  obtain ⟨r,hr,size,power⟩ := h
  have ok := ironValid p hr
  refine ⟨fun n => extend n (iron p n (r n)),extValid ok,fun n => (extPay (ok.1 n)).1,?_,?_⟩
  · intro n μ hm
    exact le_trans (extBound true p hm (ironOrdered p _) (ok.1 n))
      ((ironPower p p le_rfl (r n)).2.le.trans (size n))
  · intro n q hq μ hm
    exact ((power n q hq).trans (ironPower p q hq _).1).trans
      (extBound false q hm (ironOrdered p _) (ok.1 n))

def endpoint (b : Bool) : PairScore :=
  if b then (⟨1,by simp⟩,⟨0,by simp⟩) else (⟨0,by simp⟩,⟨1,by simp⟩)
def embed (x : Hist Bool n) : Hist PairScore n := fun i => endpoint (x i)
theorem embedPush (b : Bool) (x : Hist Bool n) :
    embed (push b x) = push (endpoint b) (embed x) := by
  funext i
  cases i using Fin.cases <;> simp [embed,push]

theorem pushMeas (a : PairScore) : Measurable (push (n:=n) a) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => simp only [headPush]; exact measurable_const
  | succ i =>
    simp only [push,Fin.cons_succ]
    exact measurable_pi_apply i

theorem integrablePay {μ : Measure (Hist PairScore n)} [IsFiniteMeasure μ]
    {f : Hist PairScore n → ℝ} (h : payoff f) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' h.1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h.2 x).1]; exact (h.2 x).2)

def toss (p : UnitScore) (μ : Measure (Hist PairScore n)) : Measure (Hist PairScore (n+1)) :=
  ENNReal.ofReal (1-p.val) • μ.map (push (endpoint false)) +
    ENNReal.ofReal p.val • μ.map (push (endpoint true))

theorem tossProb (p : UnitScore) (μ : Measure (Hist PairScore n)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (toss p μ) := by
  constructor
  simp only [toss,add_apply,smul_apply,smul_eq_mul,
    Measure.map_apply (pushMeas _) MeasurableSet.univ,Set.preimage_univ,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.property.2) p.property.1,sub_add_cancel,ENNReal.ofReal_one]

theorem tossPay (p : UnitScore) (μ : Measure (Hist PairScore n)) [IsProbabilityMeasure μ]
    {f : Hist PairScore (n+1) → ℝ} (hf : payoff f) :
    (∫ x, f x ∂toss p μ) = mix p.val
      (∫ x, f (push (endpoint false) x) ∂μ) (∫ x, f (push (endpoint true) x) ∂μ) := by
  have fin (a : PairScore) (c : ℝ) :
      IsFiniteMeasure (ENNReal.ofReal c • μ.map (push a)) := by
    constructor
    simp [Measure.map_apply (pushMeas _)]
  have int (a : PairScore) (c : ℝ) :
      Integrable f (ENNReal.ofReal c • μ.map (push a)) := by
    have := fin a c
    exact integrablePay hf
  unfold toss mix
  rw [integral_add_measure (int _ _) (int _ _),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal p.property.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2),
      integral_map (pushMeas _).aemeasurable hf.1.aestronglyMeasurable,
      integral_map (pushMeas _).aemeasurable hf.1.aestronglyMeasurable]
  rfl

theorem hard (u : Bool) (p : Profile) (n : ℕ) :
    ∃ μ : Measure (Hist PairScore n), IsProbabilityMeasure μ ∧ law u p n μ ∧
      ∀ f, payoff f → (∫ x, f x ∂μ) = coin p n (fun y => f (embed y)) := by
  induction n with
  | zero =>
    refine ⟨Measure.dirac (embed Fin.elim0),inferInstance,?_,?_⟩
    · rw [law]; infer_instance
    · intro f _
      rw [integral_dirac,coin]
  | succ n ih =>
    obtain ⟨ν,pr,hν,ih⟩ := ih
    have prob := tossProb (p n) ν
    refine ⟨toss (p n) ν,prob,?_,?_⟩
    · rw [law]
      refine ⟨prob,ν,hν,?_⟩
      intro f g hf hg _
      rw [tossPay _ _ (payMix hf hg)]
      have e0 : z (endpoint false) = 0 := by norm_num [z,endpoint]
      have e1 : z (endpoint true) = 1 := by norm_num [z,endpoint]
      simp [headPush,pastPush,e0,e1,mix,cmp]
    · intro f hf
      have h (b : Bool) : payoff (n:=n) (fun x => f (push (endpoint b) x)) :=
        ⟨hf.1.comp (pushMeas _),fun x => hf.2 _⟩
      rw [tossPay _ _ hf,ih _ (h false),ih _ (h true),coin]
      simp only [embedPush]

theorem restrictAudit {p : Profile} {α : ℝ} {target : ℕ → Profile → ℝ}
    (h : attainable p α target) : binary p α target := by
  obtain ⟨r,hr,meas,size,power⟩ := h
  refine ⟨fun n x => r n (embed x),⟨fun n x => hr.1 n _,?_⟩,?_,?_⟩
  · intro n x a
    simp only [embedPush]
    exact hr.2 _ _ _
  · intro n
    obtain ⟨μ,_,hm,eq⟩ := hard true p n
    exact (eq _ ⟨meas n,hr.1 n⟩).symm.le.trans (size n μ hm)
  · intro n q hq
    obtain ⟨μ,_,hm,eq⟩ := hard false q n
    exact (power n q hq μ hm).trans (eq _ ⟨meas n,hr.1 n⟩).le

-- Wait for exactly n pairs, then preserve the cumulative decision forever.
def waitFor (f : Tab n) : (k : ℕ) → Tab k
  | 0 => if e : 0 = n then e.symm ▸ f else fun _ => 0
  | k+1 => if e : k+1 = n then e.symm ▸ f else fun x => waitFor f k (past x)

theorem atTime (f : Tab n) : waitFor f n = f := by
  cases n <;> simp [waitFor]

theorem early (f : Tab n) (k : ℕ) (h : k < n) : waitFor f k = fun _ => 0 := by
  induction k with
  | zero => simp [waitFor,h.ne]
  | succ k ih => simp [waitFor,h.ne,ih (by omega)]

theorem waitValid (f : Tab n) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    valid (waitFor f) := by
  constructor
  · intro k
    induction k with
    | zero =>
      by_cases e : 0 = n
      · subst n; rw [atTime]; exact hf
      · simp [waitFor,e]
    | succ k ih =>
      by_cases e : k+1 = n
      · subst n; rw [atTime]; exact hf
      · rw [waitFor,dite_eq_right e]; exact fun x => ih _
  · intro k x a
    by_cases e : k+1 = n
    · subst n; rw [early f k (by omega),atTime]; exact (hf _).1
    · simp only [waitFor,dite_eq_right e,pastPush,le_refl]

theorem waitSize (p : Profile) (f : Tab n) {α : ℝ} (h : 0 ≤ α) (bound : coin p n f ≤ α)
    (k : ℕ) : coin p k (waitFor f k) ≤ α := by
  induction k with
  | zero =>
    by_cases e : 0 = n
    · subst n; rw [atTime]; exact bound
    · simpa [waitFor,e,coin] using h
  | succ k ih =>
    by_cases e : k+1 = n
    · subst n; rw [atTime]; exact bound
    · simpa only [waitFor,dite_eq_right e,coin,pastPush,mixDiag] using ih

theorem single (p q : Profile) (hq : p ≤ q) (α β : ℝ) (hα : 0 ≤ α) (k : ℕ) :
    deadline p q α β k ↔ finiteTest p q α β k := by
  constructor
  · rintro ⟨r,hr,m,size,pow⟩
    obtain ⟨μ,_,hm,eq⟩ := hard true p k
    obtain ⟨ν,_,hn,eq'⟩ := hard false q k
    exact ⟨fun y => r k (embed y),fun y => hr.1 _ _,
      (eq _ ⟨m k,hr.1 k⟩).symm.le.trans (size k μ hm),
      (pow ν hn).trans (eq' _ ⟨m k,hr.1 k⟩).le⟩
  · rintro ⟨f,hf,size,pow⟩
    have ok := ironValid p (waitValid f hf)
    refine ⟨fun i => extend i (iron p i (waitFor f i)),extValid ok,fun i => (extPay (ok.1 i)).1,?_,?_⟩
    · intro i μ hm
      exact le_trans (extBound true p hm (ironOrdered p _) (ok.1 i))
        ((ironPower p p le_rfl _).2.le.trans (waitSize p f hα size i))
    · intro μ hm
      have base : β ≤ coin q k (waitFor f k) := by rw [atTime]; exact pow
      exact (base.trans (ironPower p q hq _).1).trans (extBound false q hm (ironOrdered p _) (ok.1 k))

-- A two-deadline slice. A success at the first look is the first argument.
def twoFeasible (u v : ℝ) : Prop :=
  ∃ (f : Bool → ℝ) (g : Bool → Bool → ℝ),
    (∀ b, f b ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ b c, g b c ∈ Set.Icc (0 : ℝ) 1 ∧ f b ≤ g b c) ∧
    mix (1/2) (mix (1/2) (g false false) (g false true))
      (mix (1/2) (g true false) (g true true)) ≤ 1/4 ∧
    u ≤ mix (3/4) (f false) (f true) ∧
    v ≤ mix (3/4) (mix (3/4) (g false false) (g false true))
      (mix (3/4) (g true false) (g true true))

theorem twoFrontier (u v : ℝ) (hu : 0 ≤ u) :
    twoFeasible u v ↔ u ≤ 3/8 ∧ 8*u + 16*v ≤ 9 := by
  constructor
  · rintro ⟨f,g,hf,hg,sz,a,b⟩
    unfold mix at sz a b
    have h := (hf false).1
    have ff := (hg false false).2
    have ft := (hg false true).2
    have tf := (hg true false).2
    have tt := (hg true true).2
    constructor <;> linarith
  · rintro ⟨a,b⟩
    let x := 4*u/3
    have hx : 0 ≤ x := by unfold x; linarith
    have he : x ≤ 1/2 := by unfold x; linarith
    refine ⟨fun i => if i then x else 0,
      fun i j => if i then (if j then 1-x else x) else 0,?_,?_,?_,?_,?_⟩
    · intro i; cases i <;> simp; constructor <;> linarith
    · intro i j
      cases i <;> cases j <;> simp <;> (repeat' apply And.intro) <;> linarith
    · simp [mix]; linarith
    · simp [mix,x]
    · simp [mix,x]; linarith

end Proof
end Boundless.Curated.CS_J_FAIR_0028
open Boundless.Curated.CS_J_FAIR_0028

theorem BR.solution : Boundless.Curated.CS_J_FAIR_0028.OpenProblem := by
  intro p α ha
  exact ⟨fun _ => ⟨Proof.restrictAudit,Proof.implement⟩,
    fun q hq β n => Proof.single p q hq α β ha.1 n⟩
#print axioms BR.solution
