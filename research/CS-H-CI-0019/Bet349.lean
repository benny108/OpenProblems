import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace StreamDR
noncomputable section
def blend (q u v : ℝ) := (1-q)*u+q*v
def score (q u v a y t : ℝ) := (a-q)*(y-blend q u v)-q*(1-q)*t
theorem drift (p q u v b c : ℝ) :
    p*score q u v 1 b (b-c)+(1-p)*score q u v 0 c (b-c) =
    (p-q)*((1-q)*(b-u)+q*(c-v)) := by unfold score blend; ring
theorem robust (p q u v b c : ℝ) (h : p=q ∨ (u=b ∧ v=c)) :
    p*score q u v 1 b (b-c)+(1-p)*score q u v 0 c (b-c) = 0 := by
  rw [drift]
  rcases h with h|⟨h,k⟩
  · rw [h];ring
  · rw [h,k];ring
def unit (z : ℝ) := 0 ≤ z ∧ z ≤ 1
lemma prodBound (a b : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    -1 ≤ a*b ∧ a*b ≤ 1 := by
  rcases le_total 0 a with h|h <;> constructor <;> nlinarith [ha.1,ha.2,hb.1,hb.2]
theorem factor (q u v a y t s : ℝ) (hq : unit q) (hu : unit u) (hv : unit v)
    (ha : unit a) (hy : unit y) (ht : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ 2*s ∧ 2*s ≤ 1) :
    0 ≤ 1+s*score q u v a y t := by
  unfold unit at *
  have B : 0 ≤ blend q u v ∧ blend q u v ≤ 1 := by
    unfold blend
    constructor <;> nlinarith [hq.1,hq.2,hu.1,hu.2,hv.1,hv.2]
  have r := prodBound (a-q) (y-blend q u v) (by constructor <;> linarith [ha.1,ha.2,hq.1,hq.2])
    (by constructor <;> linarith [hy.1,hy.2,B.1,B.2])
  have w := prodBound (q*(1-q)) t (by constructor <;> nlinarith [hq.1,hq.2]) ht
  have z := prodBound (2*s) (score q u v a y t/2) hs (by unfold score;constructor <;> linarith [r.1,r.2,w.1,w.2])
  linarith [z.1]
variable {S B : Type} [Fintype B]
structure Game (S B : Type) [Fintype B] where
  next : S → B → S
  p : S → B → ℝ
  z : S → B → ℝ
  stake : S → ℝ
  nonneg : ∀ x i, 0 ≤ p x i
  total : ∀ x, ∑ i, p x i = 1
  fair : ∀ x, ∑ i, p x i * z x i = 0
  solvent : ∀ x i, 0 ≤ 1 + stake x * z x i
def hit (G : Game S B) (c : ℝ) : ℕ → S → ℝ → ℝ
  | 0, _, w => if c ≤ w then 1 else 0
  | n+1, x, w => if c ≤ w then 1 else
      ∑ i, G.p x i * hit G c n (G.next x i) (w*(1+G.stake x*G.z x i))
theorem ville (G : Game S B) (c : ℝ) (n : ℕ) (x : S) (w : ℝ) (hw : 0 ≤ w) :
    c * hit G c n x w ≤ w := by
  induction n generalizing x w with
  | zero => rw [hit];split <;> linarith
  | succ n ih =>
    rw [hit]
    split
    · linarith
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, G.p x i * (w*(1+G.stake x*G.z x i)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih _ _ (mul_nonneg hw (G.solvent x i))) (G.nonneg x i)
      _ = w := by
        have eq (i : B) : G.p x i * (w*(1+G.stake x*G.z x i)) =
            G.p x i*w + (G.p x i * G.z x i)*(w*G.stake x) := by ring
        simp_rw [eq,Finset.sum_add_distrib,← Finset.sum_mul,G.total,G.fair]
        ring
#print axioms StreamDR.ville
#print axioms StreamDR.robust
#print axioms StreamDR.factor
structure Adaptive (S B : Type) [Fintype B] where
  next : S → B → S
  prob : S → B → ℝ
  nn : ∀ x i, 0 ≤ prob x i
  norm : ∀ x, ∑ i, prob x i = 1
  a : S → B → ℝ
  y : S → B → ℝ
  q : S → ℝ
  u : S → ℝ
  v : S → ℝ
  p : S → ℝ
  b : S → ℝ
  c : S → ℝ
  s : S → ℝ
  act : ∀ x i, unit (a x i)
  outcome : ∀ x i, unit (y x i)
  propensity : ∀ x, unit (q x)
  treated : ∀ x, unit (u x)
  control : ∀ x, unit (v x)
  bet : ∀ x, -1 ≤ 2*s x ∧ 2*s x ≤ 1
  either : ∀ x, p x=q x ∨ (u x=b x ∧ v x=c x)
  treatment : ∀ x, ∑ i, prob x i * a x i = p x
  first : ∀ x, ∑ i, prob x i * (a x i*y x i) = p x*b x
  second : ∀ x, ∑ i, prob x i * y x i = p x*b x+(1-p x)*c x
def adaptiveGame (A : Adaptive S B) (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1)
    (target : ∀ x, t = A.b x-A.c x) : Game S B where
  next := A.next
  p := A.prob
  z := fun x i => score (A.q x) (A.u x) (A.v x) (A.a x i) (A.y x i) t
  stake := A.s
  nonneg := A.nn
  total := A.norm
  solvent := fun x i => factor _ _ _ _ _ _ _ (A.propensity x) (A.treated x) (A.control x)
    (A.act x i) (A.outcome x i) ht (A.bet x)
  fair := by
    intro x
    let m := blend (A.q x) (A.u x) (A.v x)
    have e (i : B) : A.prob x i * score (A.q x) (A.u x) (A.v x) (A.a x i) (A.y x i) t =
        A.prob x i*(A.a x i*A.y x i) - A.prob x i*A.a x i*m -
        A.prob x i*A.y x i*A.q x + A.prob x i*(A.q x*m-A.q x*(1-A.q x)*t) := by
      unfold score m; ring
    simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,A.first,A.treatment,A.second,A.norm]
    rw [target x]
    have h := robust _ _ _ _ _ _ (A.either x)
    unfold score at h
    unfold m
    linarith
theorem anytime (A : Adaptive S B) (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1)
    (target : ∀ x, t = A.b x-A.c x) (x : S) (n : ℕ) :
    hit (adaptiveGame A t ht target) 40 n x 1 ≤ 1/40 := by
  linarith [ville (adaptiveGame A t ht target) 40 n x 1 (by norm_num)]
#print axioms StreamDR.anytime
