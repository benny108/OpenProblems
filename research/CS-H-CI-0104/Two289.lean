import Full288
-- Bin Huang, assisted by OpenAI Codex.
namespace Two
-- a,b,c,d are rejection probabilities on 00,01,10,11.
def power (s a b c d : ℝ) := (1-s)^2*a + s*(1-s)*(b+c) + s^2*d
theorem optimal (s α : ℝ) (_hs : 0 ≤ s) (_hu : s ≤ 1)
    (ha : 0 ≤ α) (hb : α ≤ 1/2) :
    0 ≤ 2*α ∧ 2*α ≤ 1 ∧ power (1/2) (2*α) 0 0 (2*α) = α ∧
    power s (2*α) 0 0 (2*α) = α*(1+(2*s-1)^2) ∧
    power (1-s) (2*α) 0 0 (2*α) = α*(1+(2*s-1)^2) ∧
    ∀ a b c d, 0 ≤ b → 0 ≤ c → power (1/2) a b c d ≤ α →
      min (power s a b c d) (power (1-s) a b c d) ≤ α*(1+(2*s-1)^2) := by
  refine ⟨by linarith,by linarith,by unfold power;ring,by unfold power;ring,
    by unfold power;ring,?_⟩
  intro a b c d h1 h2 h
  have g := mul_le_mul_of_nonneg_right h (show 0 ≤ 1+(2*s-1)^2 by nlinarith [sq_nonneg (2*s-1)])
  have w := mul_nonneg (add_nonneg h1 h2) (sq_nonneg (2*s-1))
  have m := min_le_left (power s a b c d) (power (1-s) a b c d)
  have n := min_le_right (power s a b c d) (power (1-s) a b c d)
  unfold power at *
  linarith
#print axioms optimal
end Two
