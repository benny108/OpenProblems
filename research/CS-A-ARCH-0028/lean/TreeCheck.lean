import TreeContract
import Match395
open BoundlessResearch.Round49.TreeVerifier Exchange TreeContract Finset

theorem TreeContract.checked : TreeContract.Guarantee := by
  intro m k v h T valid p q C hc ε he hm size
  refine ⟨⟨best T,fun r => (bestExists T r).choose_spec⟩,?_⟩
  intro s hs
  have scale : Fintype.card (Path v h) * ((h:ℚ)+1)^2 ≤ 2*m*ε^2 := by
    simpa [Path,Fintype.card_fun] using size
  have g := BR.solution T valid p q C hc id
    (by intro i x y e; exact congrArg (acceptedLength (T i)) e) ε he hm scale
  have ge : expectedAcceptedLength T (law C (best (m := m) T)) ≤
      expectedAcceptedLength T (law C s) := by
    change (∑ i, ∑ x, law C (best (m := m) T) i x * reward T i x) ≤
      ∑ i, ∑ x, law C s i x * reward T i x
    rw [evaluate,evaluate]
    exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hs r (best T r)) (positive C hc r)
  exact ⟨(improve C hm hc T).2.trans ge,valid,he.le,preserve C s hm hc,
    fun D hd => (g.2.2.2 D hd).trans (add_le_add ge le_rfl)⟩
#print axioms TreeContract.checked
