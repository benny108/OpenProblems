import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic

/- Bin Huang (0009-0003-6759-8393), assisted by OpenAI Codex.
   CS-A-ARCH-0047. Rectangular output-stationary schedules. -/
namespace Tiles

structure Layer where
  B : ℕ
  K : ℕ
  N : ℕ
  A : ℕ
  G : ℕ
  P : ℕ
  M : ℕ
  L : ℕ
  pos : 0 < P

def fits (s : Layer) (i j : ℕ) :=
  1 ≤ i ∧ i ≤ s.B ∧ 1 ≤ j ∧ j ≤ s.N ∧
    s.A*i*(j+s.G) + s.P*j ≤ s.M

def width (s : Layer) (i : ℕ) :=
  min s.N ((s.M-s.A*i*s.G)/(s.A*i+s.P))

def blocks (n i : ℕ) := (n-1)/i+1
def traffic (s : Layer) (i j : ℕ) :=
  s.A*s.B*(s.N+s.K*blocks s.N j)+s.P*(s.K/s.G)*s.N*blocks s.B i

def decode (s : Layer) (i : ℕ) := s.L*blocks s.B i

theorem width_rule (s : Layer) (i j : ℕ) (p : 1 ≤ j) :
    j ≤ width s i ↔ j ≤ s.N ∧ s.A*i*(j+s.G)+s.P*j ≤ s.M := by
  have := s.pos
  rw [width,le_min_iff,Nat.le_div_iff_mul_le (by omega)]
  have h := Nat.mul_le_mul_right (s.A*i+s.P) p
  rw [one_mul] at h
  rw [show s.A*i*(j+s.G)+s.P*j = j*(s.A*i+s.P)+s.A*i*s.G by ring]
  omega

theorem dominate (s : Layer) (i j : ℕ) (h : fits s i j) :
    ∃ r, fits s r (width s r) ∧
      (∀ t, 1 ≤ t → t < r → blocks s.B r < blocks s.B t) ∧
      traffic s r (width s r) ≤ traffic s i j ∧ decode s r = decode s i := by
  obtain ⟨pi,bi,pj,nj,cap⟩ := h
  let q := (s.B-1)/i
  let r := (s.B-1)/(q+1)+1
  have pr : 1 ≤ r := Nat.succ_pos _
  have ri : r ≤ i := by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mpr
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pi).mp (Nat.lt_succ_self _)
  have eq : (s.B-1)/r = q := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul pr,Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mp (Nat.lt_succ_self _)
    · exact Nat.div_le_div_left ri pr
  have jw : j ≤ width s r := (width_rule _ _ _ pj).mpr
    ⟨nj,le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ri)) _) cap⟩
  have pw := pj.trans jw
  have same : blocks s.B r = blocks s.B i := congrArg Nat.succ eq
  refine ⟨r,⟨pr,ri.trans bi,pw,(width_rule _ _ _ pw).mp le_rfl⟩,?_,?_,by rw [decode,decode,same]⟩
  · intro t pt tr
    have l : q+1 ≤ (s.B-1)/t := by
      rw [Nat.le_div_iff_mul_le pt,Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos q)).mp (Nat.le_of_lt_succ tr)
    unfold blocks
    omega
  · rw [traffic,traffic,same]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_left jw pj) _)) _)) _

theorem quotientEnd (b i t : ℕ) (hi : 1 ≤ i) (it : i ≤ t) (q : 0 < (b-1)/i) :
    blocks b t = blocks b i ↔ t ≤ (b-1)/((b-1)/i) := by
  rw [Nat.le_div_iff_mul_le q]
  rw [mul_comm t,← Nat.le_div_iff_mul_le (hi.trans it)]
  unfold blocks
  have : (b-1)/t ≤ (b-1)/i := Nat.div_le_div_left it hi
  omega

-- Rates are one bit, one quarter MAC, one decoded value per tick.
def square (d : ℕ) : Layer := ⟨3,d,d,16,1,4,65536,d*d,by decide⟩
def compulsory (d : ℕ) := 16*3*(d+d)+4*d*d
def bottleneck (d : ℕ) := max (compulsory d) (max (4*3*d*d) (d*d))
def exactTime (d : ℕ) (i j : ℕ) :=
  max (traffic (square d) i j) (max (4*3*d*d) (decode (square d) i))

theorem lower (d i j : ℕ) : bottleneck d ≤ exactTime d i j := by
  have g (a b : ℕ) : a ≤ a * blocks d b := by
    simpa only [mul_one] using Nat.mul_le_mul_left a (show 1 ≤ blocks d b from Nat.succ_pos _)
  have z (a : ℕ) : a ≤ a * blocks 3 i := by
    simpa only [mul_one] using Nat.mul_le_mul_left a (show 1 ≤ blocks 3 i from Nat.succ_pos _)
  simp only [bottleneck,exactTime,compulsory,traffic,decode,square,Nat.div_one]
  exact max_le_max (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (g d j) _))
    (z _)) (max_le_max le_rfl (z _))

theorem changeOfRegime :
    fits (square 8) 3 8 ∧ fits (square 16) 3 16 ∧
    exactTime 8 3 8 = bottleneck 8 ∧ exactTime 16 3 16 = bottleneck 16 ∧
    4*3*8*8 < compulsory 8 ∧ compulsory 16 < 4*3*16*16 := by unfold fits; decide
end Tiles
