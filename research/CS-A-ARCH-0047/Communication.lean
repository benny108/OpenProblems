import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/- CS-A-ARCH-0047, Bin Huang (0009-0003-6759-8393). Assisted by OpenAI Codex.
   Communication bounds for arbitrary sets of classical multiply-accumulates. -/
namespace Traffic
open Finset
abbrev Op := ℕ × ℕ × ℕ
def x (t : Op) := (t.1,t.2.1)
def w (t : Op) := (t.2.1,t.2.2)
def y (t : Op) := (t.1,t.2.2)

theorem projection (s : Finset Op) :
    s.card^2 ≤ (s.image y).card * ((s.image x).card * (s.image w).card) := by
  let Y := s.image y
  let F := fun a => s.filter (fun t => y t = a)
  let P := fun a => F a ×ˢ F a
  have sf : s.card = ∑ a ∈ Y, (F a).card :=
    card_eq_sum_card_fiberwise (f := y) (fun _ h => mem_image_of_mem _ h)
  have cs := sum_mul_sq_le_sq_mul_sq Y (fun _ => (1:ℕ)) (fun a => (F a).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at cs
  rw [sf]
  apply cs.trans
  apply Nat.mul_le_mul_left
  have pairs : (Y.biUnion P).card = ∑ a ∈ Y, (F a).card^2 := by
    rw [card_biUnion]
    · simp only [P,card_product,sq]
    · intro a _ b _ ne
      apply disjoint_left.mpr
      intro z ha hb
      exact ne ((mem_filter.mp (mem_product.mp ha).1).2.symm.trans
        (mem_filter.mp (mem_product.mp hb).1).2)
  rw [← pairs,← card_product]
  apply card_le_card_of_injOn (fun z : Op × Op => (x z.1,w z.2))
  · intro z hz
    obtain ⟨a,_,h⟩ := mem_biUnion.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mp (mem_product.mp h).1).1,
      mem_image_of_mem _ (mem_filter.mp (mem_product.mp h).2).1⟩
  · intro u hu v hv eq
    have same (z : Op × Op) (hz : z ∈ Y.biUnion P) : y z.1 = y z.2 := by
      obtain ⟨a,_,h⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp (mem_product.mp h).1).2.trans
        (mem_filter.mp (mem_product.mp h).2).2.symm
    have a := same u hu
    have b := same v hv
    simp only [x,w,y,Prod.mk.injEq] at a b eq
    exact Prod.ext (Prod.ext eq.1.1 (Prod.ext eq.1.2 (a.2.trans (eq.2.2.trans b.2.symm))))
      (Prod.ext (a.1.symm.trans (eq.1.1.trans b.1)) (Prod.ext eq.2.1 eq.2.2))

def phase (A W H : ℕ) (s : Finset Op) :=
  A*(s.image x).card ≤ 3*H ∧ W*(s.image w).card ≤ 3*H ∧ A*(s.image y).card ≤ 3*H

theorem localBound {A W H : ℕ} {s : Finset Op} (h : phase A W H s) :
    A^2*W*s.card^2 ≤ (3*H)^3 := by
  apply le_trans (Nat.mul_le_mul_left _ (projection s))
  calc
    _ = (A*(s.image y).card)*((A*(s.image x).card)*(W*(s.image w).card)) := by ring
    _ ≤ (3*H)*((3*H)*(3*H)) := Nat.mul_le_mul h.2.2 (Nat.mul_le_mul h.1 h.2.1)
    _ = _ := by ring

theorem globalBound {A W H M Q : ℕ} {jobs : Finset Op}
    (parts : Finset ℕ) (ops : ℕ → Finset Op)
    (cover : jobs ⊆ parts.biUnion ops)
    (sizes : ∀ i ∈ parts, phase A W H (ops i))
    (budget : parts.card*H ≤ 2*Q) (cap : H ≤ M) :
    A^2*W*jobs.card^2 ≤ 108*M*Q^2 := by
  have num := (card_le_card cover).trans card_biUnion_le
  have cs := sum_mul_sq_le_sq_mul_sq parts (fun _ => (1:ℕ)) (fun i => (ops i).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at cs
  apply le_trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left num 2).trans cs))
  rw [mul_left_comm,Finset.mul_sum]
  have u := sum_le_card_nsmul parts (fun i => A^2*W*(ops i).card^2) ((3*H)^3)
    (fun i hi => localBound (sizes i hi))
  simp only [nsmul_eq_mul,Nat.cast_id] at u
  apply le_trans (Nat.mul_le_mul_left _ u)
  calc
    _ = 27*H*(parts.card*H)^2 := by ring
    _ ≤ 27*M*(2*Q)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ cap) (Nat.pow_le_pow_left budget 2)
    _ = _ := by ring

theorem pairBound {A W H : ℕ} {s : Finset Op} (h : phase A W H s) :
    A^2*s.card ≤ 9*H^2 := by
  have inj : s.card ≤ ((s.image x) ×ˢ (s.image y)).card := by
    apply card_le_card_of_injOn (fun t => (x t,y t))
    · intro t ht
      exact mem_product.mpr ⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht⟩
    · intro a _ b _ e
      simp only [x,y,Prod.mk.injEq] at e
      exact Prod.ext e.1.1 (Prod.ext e.1.2 e.2.2)
  rw [card_product] at inj
  apply le_trans (Nat.mul_le_mul_left _ inj)
  calc
    _ = A*(s.image x).card*(A*(s.image y).card) := by ring
    _ ≤ 3*H*(3*H) := Nat.mul_le_mul h.1 h.2.2
    _ = _ := by ring

theorem activationBound {A W H M Q : ℕ} {jobs : Finset Op}
    (parts : Finset ℕ) (ops : ℕ → Finset Op)
    (cover : jobs ⊆ parts.biUnion ops)
    (sizes : ∀ i ∈ parts, phase A W H (ops i))
    (budget : parts.card*H ≤ 2*Q) (cap : H ≤ M) :
    A^2*jobs.card ≤ 18*M*Q := by
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le))
  rw [mul_sum]
  have u := sum_le_card_nsmul parts (fun i => A^2*(ops i).card) (9*H^2)
    (fun i hi => pairBound (sizes i hi))
  simp only [nsmul_eq_mul,Nat.cast_id] at u
  apply u.trans
  calc
    _ = 9*H*(parts.card*H) := by ring
    _ ≤ 9*M*(2*Q) := Nat.mul_le_mul (Nat.mul_le_mul_left _ cap) budget
    _ = _ := by ring
end Traffic
