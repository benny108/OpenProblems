import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang, ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Orientation
noncomputable section
abbrev Shock := Bool × Bool
def coin (p : ℝ) (b : Bool) := if b then p else 1-p
def mass (p : ℝ) (s : Shock) := coin p s.1 * coin p s.2
def obs (d : Bool) (s : Shock) :=
  let r := s.1.toNat
  let y := r+s.2.toNat
  if d then (r,y) else (y,r)
variable {n : ℕ}
def weight (p : ℝ) (s : Fin n → Shock) := ∏ i, mass p (s i)
def dark (s : Fin n → Shock) := ∀ i, (s i).2 = false
instance (s : Fin n → Shock) : Decidable (dark s) := by unfold dark;infer_instance
def history (d : Bool) (s : Fin n → Shock) := fun i => obs d (s i)
def decode (x : Fin n → ℕ × ℕ) (d : Bool) : ℝ :=
  if ∀ i, (x i).1 = (x i).2 then 1/2 else
  if ∃ i, if d then (x i).1 < (x i).2 else (x i).2 < (x i).1 then 1 else 0
lemma blind (s : Fin n → Shock) (h : dark s) : history true s = history false s := by
  funext i;simp [history,obs,h i]
lemma recover (s : Fin n → Shock) (d : Bool) :
    decode (history d s) d = if dark s then 1/2 else 1 := by
  by_cases h : dark s
  · have e (i : Fin n) : (history d s i).1 = (history d s i).2 := by
      cases d <;> simp [history,obs,h i]
    rw [decode,ite_eq_left e,ite_eq_left h]
  rw [ite_eq_right h]
  unfold dark at h
  push Not at h
  obtain ⟨i,k⟩ := h
  have l : (s i).2 = true := by simpa using k
  have a : ¬∀ j, (history d s j).1 = (history d s j).2 := by
    intro e;specialize e i;cases d <;> simp [history,obs,l] at e
  rw [decode,ite_eq_right a]
  apply ite_eq_left
  exact ⟨i,by cases d <;> simp [history,obs,l]⟩
lemma darkProb (p : ℝ) (n : ℕ) :
    (∑ s : Fin n → Shock, if dark s then weight p s else 0) = (1-p)^n := by
  let f := fun z : Shock => if z.2 = false then mass p z else 0
  have a : ∑ z, f z = 1-p := by simp [Fintype.sum_prod_type,f,mass,coin];ring
  have e (s : Fin n → Shock) : (if dark s then weight p s else 0) = ∏ i, f (s i) := by
    split
    · rename_i h
      exact Finset.prod_congr rfl fun i _ => by simp [f,h i]
    · rename_i h
      unfold dark at h;push Not at h
      obtain ⟨i,k⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,k])).symm
  simp_rw [e]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Shock) (fun _ z => f z)]
  simp [a]
end
end Orientation
namespace Orientation
noncomputable section
variable {n : ℕ}
def risk (p : ℝ) (g : (Fin n → ℕ × ℕ) → ℝ) (d : Bool) :=
  ∑ s, weight p s * (if d then 1-g (history d s) else g (history d s))
def guess (x : Fin n → ℕ × ℕ) := decode x true
lemma complement (s : Fin n → Shock) :
    guess (history false s) = if dark s then 1/2 else 0 := by
  by_cases h : dark s
  · rw [← blind s h,guess,recover,ite_eq_left h,ite_eq_left h]
  have a : ¬∀ i, (history false s i).1 = (history false s i).2 := by
    intro e
    apply h
    intro j
    specialize e j
    cases k : (s j).2 <;> simp [history,obs,k] at *
  have b : ¬∃ i, (history false s i).1 < (history false s i).2 := by
    simp [history,obs]
  simp [guess,decode,a,b,h]
theorem exactRisk (p : ℝ) (n : ℕ) (d : Bool) :
    risk (n:=n) p guess d = (1-p)^n/2 := by
  rw [← darkProb,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  cases d
  · rw [complement];by_cases h : dark s <;> simp [h]
  · rw [guess,recover];by_cases h : dark s <;> simp [h]; norm_num
theorem lower (p : ℝ) (hp : 0 ≤ p) (up : p ≤ 1)
    (g : (Fin n → ℕ × ℕ) → ℝ) (h : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (1-p)^n/2 ≤ max (risk p g true) (risk p g false) := by
  have k : (1-p)^n ≤ risk p g true + risk p g false := by
    unfold risk
    rw [← darkProb,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    have a : 0 ≤ weight p s := by
      apply Finset.prod_nonneg
      intro i _
      unfold mass coin
      split_ifs <;> exact mul_nonneg (by linarith) (by linarith)
    by_cases b : dark s
    · simp [b,blind s b];linarith
    · simp only [ite_eq_right b,Bool.false_eq_true,ite_false,ite_true]
      exact add_nonneg (mul_nonneg a (sub_nonneg.mpr (h _).2)) (mul_nonneg a (h _).1)
  linarith [le_max_left (risk p g true) (risk p g false),le_max_right (risk p g true) (risk p g false)]
end
end Orientation
#print axioms Orientation.lower
#print axioms Orientation.exactRisk
