import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
-- CS-A-ARCH-0049. Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Fluid
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem reciprocal (a b c t : K) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hu : t ≤ 1) (h : t*a+(1-t)*b ≤ c) :
    1/c ≤ t/a+(1-t)/b := by
  have hm : 0 < t*a+(1-t)*b := by
    rcases lt_or_eq_of_le ht with p|p
    · exact add_pos_of_pos_of_nonneg (mul_pos p ha) (mul_nonneg (sub_nonneg.mpr hu) hb.le)
    · rw [← p]; simpa
  apply le_trans (one_div_le_one_div_of_le hm h)
  rw [div_add_div _ _ ha.ne' hb.ne',div_le_div_iff₀ hm (mul_pos ha hb)]
  nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (a-b))]

structure Clock (K : Type) [Field K] [LinearOrder K] where
  allowed : K → K → Prop
  freq : K → K → K
  pos : ∀ x y, allowed x y → 0 < freq x y
  convex : ∀ x y u v t, allowed x y → allowed u v → 0 ≤ t → t ≤ 1 →
    allowed (t*x+(1-t)*u) (t*y+(1-t)*v)
  concave : ∀ x y u v t, allowed x y → allowed u v → 0 ≤ t → t ≤ 1 →
    t*freq x y+(1-t)*freq u v ≤ freq (t*x+(1-t)*u) (t*y+(1-t)*v)

inductive Mix (f : Clock K) : K → K → K → Prop
| point {x y} (h : f.allowed x y) : Mix f x y (1/f.freq x y)
| merge {x y u v p q t} (a : Mix f x y p) (b : Mix f u v q)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    Mix f (t*x+(1-t)*u) (t*y+(1-t)*v) (t*p+(1-t)*q)

theorem collapse (f : Clock K) {x y p} (h : Mix f x y p) :
    f.allowed x y ∧ 1/f.freq x y ≤ p := by
  induction h with
  | point a => exact ⟨a,le_rfl⟩
  | @merge x y u v p q t _ _ ht hu a b =>
    refine ⟨f.convex _ _ _ _ _ a.1 b.1 ht hu,?_⟩
    have e := reciprocal _ _ _ _ (f.pos _ _ a.1) (f.pos _ _ b.1) ht hu
      (f.concave _ _ _ _ _ a.1 b.1 ht hu)
    rw [← mul_one_div t, ← mul_one_div (1-t)] at e
    exact e.trans (add_le_add (mul_le_mul_of_nonneg_left a.2 ht)
      (mul_le_mul_of_nonneg_left b.2 (sub_nonneg.mpr hu)))

theorem deadline (f : Clock K) (m v mem T : K) :
    (∃ C p : K, 0 < C ∧ Mix f (m/C) (v/C) p ∧ max mem (C*p) ≤ T) ↔
    ∃ C : K, 0 < C ∧ f.allowed (m/C) (v/C) ∧
      max mem (C*(1/f.freq (m/C) (v/C))) ≤ T := by
  constructor
  · rintro ⟨C,p,hc,h,b⟩
    obtain ⟨ok,le⟩ := collapse f h
    exact ⟨C,hc,ok,(max_le_max le_rfl (mul_le_mul_of_nonneg_left le hc.le)).trans b⟩
  · rintro ⟨C,hc,ok,b⟩
    exact ⟨C,_,hc,.point ok,b⟩

theorem tangent (a b t z : K) (hb : 0 ≤ b)
    (hs : (a-2*b*t)*(z-t) ≤ 0) :
    z*(a-b*z) ≤ t*(a-b*t) := by
  nlinarith [mul_nonneg hb (sq_nonneg (z-t))]

theorem peak (a b c d t L : K) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : t*(a-b*t) = t*(c-d*t)) (hl : 0 ≤ a-2*b*t)
    (hr : c-2*d*t ≤ 0 ∨ t = L) (z : K) (hz : z ≤ L) :
    min (z*(a-b*z)) (z*(c-d*z)) ≤ t*(a-b*t) := by
  rcases le_total z t with l|r
  · exact (min_le_left _ _).trans (tangent _ _ _ _ hb
      (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr l)))
  · rw [he]
    apply (min_le_right _ _).trans
    apply tangent _ _ _ _ hd
    rcases hr with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr r)
    · rw [le_antisymm (hz.trans_eq h.symm) r,sub_self,mul_zero]
end Fluid
#print axioms Fluid.deadline
#print axioms Fluid.peak
