import Mathlib.Data.Nat.Find
-- CS-A-ARCH-0042. Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Switch
variable {S A : Type}
def Safe (E : S → A → S → Bool → Prop) (H : ℕ) (s : S) :=
  ∃ W : S → ℕ → Prop, W s H ∧ ∀ u k, W u k → 0 < k ∧ k ≤ H ∧
    ∃ a, (∃ v b, E u a v b) ∧ ∀ v b, E u a v b → W v (if b then H else k-1)
def Ranked (E : S → A → S → Bool → Prop) (H : ℕ) (s : S) :=
  ∃ R : S → Prop, R s ∧ ∃ r : S → ℕ, ∀ u, R u → 0 < r u ∧ r u ≤ H ∧
    ∃ a, (∃ v b, E u a v b) ∧ ∀ v b, E u a v b → R v ∧ (b = false → r v < r u)
theorem exactRank (E : S → A → S → Bool → Prop) (H : ℕ) (s : S) :
    Safe E H s ↔ Ranked E H s := by
  classical
  constructor
  · rintro ⟨W,start,step⟩
    let r := fun u => if h : ∃ k, W u k then Nat.find h else 0
    refine ⟨fun u => ∃ k, W u k, ⟨H,start⟩, r, ?_⟩
    intro u hu
    change ∃ k, W u k at hu
    have ok : W u (r u) := by simp only [r,dite_eq_left hu]; exact Nat.find_spec hu
    obtain ⟨pos,cap,a,live,h⟩ := step u _ ok
    refine ⟨pos,cap,a,live,?_⟩
    intro v b e
    have w := h v b e
    have hv : ∃ k, W v k := ⟨_,w⟩
    refine ⟨hv,?_⟩
    intro hb
    subst b
    rw [show r v = Nat.find hv by simp [r,hv]]
    have m := Nat.find_min' hv w
    change Nat.find hv ≤ r u - 1 at m
    omega
  · rintro ⟨R,start,r,step⟩
    refine ⟨fun u k => R u ∧ r u ≤ k ∧ k ≤ H, ⟨start,(step s start).2.1,le_rfl⟩,?_⟩
    rintro u k ⟨hu,lo,hi⟩
    obtain ⟨pos,_,a,live,h⟩ := step u hu
    refine ⟨by omega,hi,a,live,?_⟩
    intro v b e
    obtain ⟨hv,dec⟩ := h v b e
    refine ⟨hv,?_⟩
    cases b
    · have := dec rfl
      simp
      omega
    · exact ⟨(step v hv).2.1,le_rfl⟩
end Switch
#print axioms Switch.exactRank
