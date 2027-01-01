import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace RuleCharge
variable {R : Type} [Fintype R] [DecidableEq R]
inductive Tree (R : Type)
| base
| join (r : R) (left right : Tree R)
def count (r : R) : Tree R → ℕ
| .base => 0
| .join s l u => (if r=s then 1 else 0)+count r l+count r u
noncomputable def cost (w : R → ℝ) : Tree R → ℝ
| .base => 0
| .join s l u => w s + cost w l + cost w u
lemma price (w : R → ℝ) (t : Tree R) :
    cost w t = ∑ r, (count r t : ℝ)*w r := by
  induction t with
  | base => simp [cost,count]
  | join s l u hl hu =>
    simp [cost,count,hl,hu,add_mul,Finset.sum_add_distrib,ite_mul]
variable {I : Type} [Fintype I]
theorem budget (trees : I → Tree R) (cap : R → ℕ) (h : ∀ r, 0 < cap r)
    (bound : ∀ r, ∑ i, count r (trees i) ≤ cap r) :
    ∑ i, cost (fun r => 1/(cap r : ℝ)) (trees i) ≤ (Fintype.card R : ℝ) := by
  simp_rw [price]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : R, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      rw [← Finset.sum_mul]
      have p : (0:ℝ) < cap r := by exact_mod_cast h r
      rw [← mul_div_assoc,div_le_iff₀ p,mul_one,one_mul]
      exact_mod_cast bound r
    _ = _ := by simp
#print axioms RuleCharge.budget
