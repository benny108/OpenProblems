import DraftContract
import Import393
open BoundlessResearch.Round49.MultiDraft Auction DraftContract Finset

theorem DraftContract.checked : DraftContract.Guarantee := by
  classical
  intro m v n p q ε he hm size
  constructor
  · let _ := Fintype.ofInjective (fun a : Equiv.Perm (Fin m) => (a : Fin m → Fin m))
      (fun _ _ e => Equiv.ext (congrFun e))
    have ex (r : Rows m v n) : ∃ a, ∀ b, hits r b ≤ hits r a := by
      obtain ⟨a,_,g⟩ := exists_max_image univ (hits r) ⟨Equiv.refl _,mem_univ _⟩
      exact ⟨a,fun b => g b (mem_univ _)⟩
    exact ⟨fun r => (ex r).choose,fun r => (ex r).choose_spec⟩
  intro s hs
  let L := ⌈2/ε⌉₊
  have levels : 2 ≤ (L:ℚ)*ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have b := allRuns p q L ε he size levels (select L) (fun r => (available L r).choose_spec)
  change NearOptimalVerifier p q ε (law p q s)
  refine ⟨he.le, exactLaw hm p q s,fun D hd => (b.2.2 D hd).trans (add_le_add ?_ le_rfl)⟩
  rw [scoreLaw,scoreLaw]
  apply sum_le_sum
  intro r _
  have w : 0 ≤ iid (pairWeight (draftMass q) p) r :=
    prod_nonneg fun i _ => mul_nonneg (prod_nonneg fun j _ => (q j).nonnegative _)
      (p.nonnegative _)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (hs r (select L r)) (Nat.cast_nonneg m)) w
#print axioms DraftContract.checked
