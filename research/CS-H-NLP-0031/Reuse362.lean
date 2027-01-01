import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Reuse
inductive Tree (R : Type)
| leaf
| node (r : R) (left right : Tree R)
variable {R : Type} [DecidableEq R] [Fintype R]
def uses (r : R) : Tree R → ℕ
| .leaf => 0
| .node s l u => (if r=s then 1 else 0)+uses r l+uses r u
def tiles (keep : R → Prop) [DecidablePred keep] : Tree R → ℕ
| .leaf => 1
| .node s l u => if keep s then 1 else tiles keep l+tiles keep u
lemma cut (keep : R → Prop) [DecidablePred keep] (t : Tree R) :
    tiles keep t ≤ 1+∑ r, if keep r then 0 else uses r t := by
  induction t with
  | leaf => simp [tiles,uses]
  | node s l u hl hu =>
    rw [tiles]
    split
    · omega
    · rename_i h
      have e (r : R) : (if keep r then 0 else uses r (.node s l u)) =
          (if r=s then 1 else 0)+(if keep r then 0 else uses r l)+(if keep r then 0 else uses r u) := by
        by_cases eq : r=s
        · subst r;simp [uses,h]
        · simp [uses,eq];split <;> simp_all
      simp_rw [e,Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      omega
variable {I : Type} [Fintype I]
theorem residual (f : I → Tree R) (keep : R → Prop) [DecidablePred keep]
    (single : ∀ r, ¬keep r → ∑ i, uses r (f i) ≤ 1) :
    ∑ i, tiles keep (f i) ≤ Fintype.card I + (Finset.univ.filter (fun r => ¬keep r)).card := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cut keep (f i))
  rw [Finset.sum_add_distrib,Finset.sum_comm] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  have eq : (Finset.univ.filter (fun r => ¬keep r)).card = ∑ r, if ¬keep r then 1 else (0:ℕ) := by rw [← Finset.sum_filter];simp
  rw [eq]
  apply Finset.sum_le_sum
  intro r _
  by_cases a : keep r
  · simp [a]
  · simpa [a] using single r a
#print axioms Reuse.residual
