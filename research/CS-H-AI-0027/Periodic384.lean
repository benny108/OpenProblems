import Mathlib.Analysis.Real.Sqrt
namespace Periodic
variable {X Y J G : Type}
theorem liftCover (par : X → Y) (idx : X → J) (zero : J)
    (toggle : X → G → J → X) (flip : Y → G → Y) (C : Set Y)
    (hp : ∀ x g j, par (toggle x g j) = flip (par x) g)
    (hi : ∀ x g, idx (toggle x g (idx x)) = zero)
    (cover : ∀ y, ∃ g, flip y g ∈ C) :
    ∀ x, ∃ g j, par (toggle x g j) ∈ C ∧ idx (toggle x g j) = zero := by
  intro x
  obtain ⟨g,hg⟩ := cover (par x)
  exact ⟨g,idx x,by rw [hp]; exact hg,hi x g⟩

theorem density (n d m k L : ℕ) (hr : n < (d+1)*m) :
    d*(n*(2*k*L)) ≤ (d+1)*m*(2*k*L)*d := by
  rw [mul_comm d]
  exact Nat.mul_le_mul_right d (Nat.mul_le_mul_right _ hr.le)

theorem gapBound (N h : ℕ) (hp : 0 < N) (hs : h ≤ N)
    (errors : Fin h → ℚ) (small : ∀ i, |errors i| ≤ 1/(2*(N:ℚ))) :
    |∑ i, errors i| ≤ 1/2 := by
  calc
    _ ≤ ∑ i, |errors i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin h, 1/(2*(N:ℚ)) := Finset.sum_le_sum fun i _ => small i
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℚ)<2)]
      have h' : (h:ℚ) ≤ N := by exact_mod_cast hs
      field_simp
      linarith
#print axioms liftCover
#print axioms gapBound
end Periodic
