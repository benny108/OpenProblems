import Full298
-- Bin Huang, ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
open Boundless.Curated.CS_H_CI_0056
namespace Trim
variable {I Ω : Type} [Fintype I] [Fintype Ω]
theorem worst (N : Noise I Ω) (p q : I → ℝ) :
    IsGreatest {z | ∃ y : I → ℝ, (∀ i, |y i| ≤ 1) ∧ z =
      ∑ o, N.μ o * (target q y + target q (N.z o) - target p y)^2}
      (variance N.v q + (drift p q)^2) := by
  constructor
  · obtain ⟨y,h,e⟩ := (bias p q).1
    exact ⟨y,h,by rw [mse,e,sq_abs]⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [mse]
    have h := (bias p q).2 (show |target q y-target p y| ∈
      {r | ∃ z : I → ℝ, (∀ i, |z i| ≤ 1) ∧ r = |target q z-target p z|} from ⟨y,hy,rfl⟩)
    exact add_le_add le_rfl (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2)

theorem certificate (p v : I → ℝ) (hv : ∀ i, 0 < v i) (a b : ℝ) (hab : a ≤ b)
    (h : ∑ i, clamp p v a b i = 1) (r : I → ℝ) (hr : ∑ i, r i = 1)
    (e : b-a = 2*drift p (clamp p v a b)) :
    let q := clamp p v a b
    variance v q + (drift p q)^2 + variance v (r-q) +
      (drift p r-drift p q)^2 ≤ variance v r + (drift p r)^2 := by
  have k := frontier p v hv a b hab h r hr
  dsimp only at k ⊢
  rw [e] at k
  linarith

theorem exampleRisk (x : ℝ) :
    (1-x)^2 + 9*x^2 + (2*x-1)^2 = 19/14 + 14*(x-3/14)^2 := by ring
#print axioms worst
#print axioms certificate
#print axioms exampleRisk
end Trim
