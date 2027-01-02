import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0049.
namespace Power
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def cost (m v a b c z : K) := (m-z)*a + (v-z)*b + z*c
def choice (m v a b c : K) := if c ≤ a+b then min m v else 0

theorem optimum (m v a b c mem : K) (hm : 0 ≤ m) (hv : 0 ≤ v) :
    let z := choice m v a b c
    0 ≤ z ∧ z ≤ m ∧ z ≤ v ∧
    ∀ t, 0 ≤ t → t ≤ m → t ≤ v →
      max mem (cost m v a b c z) ≤ max mem (cost m v a b c t) := by
  unfold choice
  split
  · rename_i h
    refine ⟨le_min hm hv,min_le_left _ _,min_le_right _ _,?_⟩
    intro t _ l r
    apply max_le_max le_rfl
    unfold cost
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_min l r)) (sub_nonneg.mpr h)]
  · rename_i h
    refine ⟨le_rfl,hm,hv,?_⟩
    intro t ht _ _
    apply max_le_max le_rfl
    unfold cost
    nlinarith [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge h))]

theorem certificate (m v a b c z u w : K) (hm : z ≤ m) (hv : z ≤ v)
    (hz : 0 ≤ z) (ha : u ≤ a) (hb : w ≤ b) (hc : u+w ≤ c) :
    m*u+v*w ≤ cost m v a b c z := by
  unfold cost
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ha),
    mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hb),
    mul_nonneg hz (sub_nonneg.mpr hc)]

theorem tight (m v a b c : K) :
    ∃ u w, u ≤ a ∧ w ≤ b ∧ u+w ≤ c ∧
      m*u+v*w = cost m v a b c (choice m v a b c) := by
  unfold choice cost
  split
  · rename_i h
    rcases le_total m v with l|l
    · rw [min_eq_left l]
      exact ⟨c-b,b,by linarith,le_rfl,by linarith,by ring⟩
    · rw [min_eq_right l]
      exact ⟨a,c-a,le_rfl,by linarith,by linarith,by ring⟩
  · rename_i h
    exact ⟨a,b,le_rfl,le_rfl,by linarith,by ring⟩
end Power
#print axioms Power.optimum
#print axioms Power.certificate
#print axioms Power.tight
