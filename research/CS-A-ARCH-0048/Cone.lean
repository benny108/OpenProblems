import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
open Finset
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0048.
namespace Cone
abbrev Wires := Finset ℕ
inductive Expand : Wires → Wires → ℕ → Prop
| stop (s) : Expand s s 0
| gate {s t n} (w x y : ℕ) (live : w ∈ s)
    (rest : Expand (insert x (insert y (s.erase w))) t n) : Expand s t (n+1)

theorem size {s t n} (h : Expand s t n) : t.card ≤ s.card + n := by
  induction h with
  | stop => omega
  | @gate s t n w x y live _ ih =>
    have a := card_insert_le x (insert y (s.erase w))
    have b := card_insert_le y (s.erase w)
    have c := card_erase_add_one live
    omega

inductive Layers : Wires → Wires → ℕ → Prop
| stop (s) : Layers s s 0
| layer {s u t k d} (step : Expand s u k) (once : k ≤ s.card)
    (rest : Layers u t d) : Layers s t (d+1)

theorem depth {s t d} (h : Layers s t d) : t.card ≤ s.card * 2^d := by
  induction h with
  | stop => simp
  | @layer s u t k d step once _ ih =>
    have a := size step
    have b : u.card ≤ s.card*2 := by omega
    exact ih.trans ((Nat.mul_le_mul_right (2^d) b).trans_eq (by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]))

theorem bounds {s n d} (out : ℕ) (a : Expand {out} s n) (b : Layers {out} s d) :
    s.card ≤ n+1 ∧ s.card ≤ 2^d := by
  simpa [Nat.add_comm] using And.intro (size a) (depth b)
end Cone
#print axioms Cone.bounds
