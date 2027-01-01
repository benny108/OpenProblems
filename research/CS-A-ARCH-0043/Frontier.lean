import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/- CS-A-ARCH-0043. Bin Huang (@benny108), ORCID 0009-0003-6759-8393.
   OpenAI Codex assisted. Ordered replay subproblem. -/
namespace Rollback
open Finset

def Covers (K M R : ℕ) : Prop :=
  ∃ C : Finset ℕ, 0 ∈ C ∧ C ⊆ range (K+1) ∧ C.card ≤ M ∧
    ∀ i ≤ K, ∃ c ∈ C, c ≤ i ∧ i ≤ c+R

theorem frontier (K M R : ℕ) : Covers K M R ↔ K < M*(R+1) := by
  constructor
  · rintro ⟨C,_,_,m,h⟩
    have sub : range (K+1) ⊆ (C ×ˢ range (R+1)).image (fun p => p.1+p.2) := by
      intro i hi
      obtain ⟨c,hc,a,b⟩ := h i (by simp at hi;omega)
      exact mem_image.mpr ⟨(c,i-c),mem_product.mpr ⟨hc,mem_range.mpr (by omega)⟩,
        Nat.add_sub_of_le a⟩
    have l := (card_le_card sub).trans card_image_le
    rw [card_range,card_product,card_range] at l
    exact l.trans (Nat.mul_le_mul_right _ m)
  · intro bound
    let f := fun i : ℕ => i*(R+1)
    refine ⟨(range (K/(R+1)+1)).image f,mem_image.mpr ⟨0,by simp,by simp [f]⟩,?_,?_,?_⟩
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < R+1)).mp
        (Nat.le_of_lt_succ (mem_range.mp hi))))
    · apply card_image_le.trans
      rw [card_range]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < R+1)).mpr bound
    · intro i hi
      refine ⟨f (i/(R+1)),mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right hi)),rfl⟩,Nat.div_mul_le_self _ _,?_⟩
      have e := Nat.mod_add_div i (R+1)
      rw [Nat.mul_comm (R+1)] at e
      have := Nat.mod_lt i (by omega : 0 < R+1)
      unfold f
      omega

theorem optimalRadius (K M R : ℕ) (h : 0 < M) : Covers K M R ↔ K/M ≤ R := by
  rw [frontier,Nat.mul_comm,← Nat.div_lt_iff_lt_mul h]
  omega
end Rollback
