-- CS-H-CI-0089. Bin Huang (@benny108) with OpenAI Codex.
namespace Sampling

-- Expected squared loss when selecting m positions without replacement.
-- Reachable calls have integral 0 <= m <= length. Zero-weight branches
-- are defined everywhere and contribute nothing.
def loss : List Rat → Rat → Rat → Rat
  | [], _, z => z^2
  | x::xs, m, z =>
    let n := (xs.length:Rat)+1
    (m*loss xs (m-1) (z+x) + (n-m)*loss xs m z)/n

def sq (xs : List Rat) := (xs.map fun x => x^2).sum

def form (n m z s t : Rat) :=
  n*(n-1)*z^2 + m*(n-1)*(2*z*s+t) + m*(m-1)*(s^2-t)

theorem step (n m z s t x a b : Rat) (p : 1<n)
    (ha : n*(n-1)*a = form n (m-1) (z+x) s t)
    (hb : n*(n-1)*b = form n m z s t) :
    (n+1)*n*((m*a+(n+1-m)*b)/(n+1)) =
      form (n+1) m z (x+s) (x^2+t) := by
  have e := Rat.div_mul_cancel (a := m*a+(n+1-m)*b) (show n+1≠0 by grind)
  have k : (n-1)*(n*(m*a+(n+1-m)*b)) =
      m*form n (m-1) (z+x) s t + (n+1-m)*form n m z s t := by
    rw [← ha, ← hb]
    grind
  have j : m*form n (m-1) (z+x) s t + (n+1-m)*form n m z s t =
      (n-1)*form (n+1) m z (x+s) (x^2+t) := by
    unfold form
    grind
  rw [j] at k
  have c : n*(m*a+(n+1-m)*b) = form (n+1) m z (x+s) (x^2+t) := by grind
  rw [← c]
  grind

theorem exact (xs : List Rat) (m z : Rat) (len : 2 ≤ xs.length) :
    (xs.length:Rat)*(xs.length-1:Rat)*loss xs m z =
    form xs.length m z xs.sum (sq xs) := by
  induction xs generalizing m z with
  | nil => simp at len
  | cons x xs ih =>
    by_cases h : 2 ≤ xs.length
    · have p : 1 < (xs.length:Rat) := by
        have v : 0 < ((xs.length-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
        have w : (xs.length:Rat) = ((xs.length-1:Nat):Rat)+1 := by
          conv => lhs; rw [show xs.length = xs.length-1+1 by omega]
          simp
        grind
      have r := step _ m z xs.sum (sq xs) x _ _ p (ih (m-1) (z+x) h) (ih m z h)
      rw [loss,List.length_cons,List.sum_cons]
      have f : sq (x::xs) = x^2+sq xs := by simp [sq]
      rw [f]
      simp at r ⊢
      rw [show (xs.length:Rat)+1-1=xs.length by grind]
      exact r
    · cases xs with
      | nil => simp at len
      | cons y ys =>
        have t : ys=[] := by cases ys <;> simp_all
        subst ys
        simp [sq,form,loss]
        grind

theorem center (n m d s t : Rat) (h : 0<n) :
    n * form n m (m*d-m*s/n) s t =
      n^2*(n-1)*m^2*d^2 + m*(n-m)*(n*t-s^2) := by
  have e := Rat.div_mul_cancel (a:=m*s) (show n≠0 by grind)
  generalize m*s/n = u at *
  have v : n*(m*d-u)=n*m*d-m*s := by grind
  have j : n*form n m (m*d-u) s t =
      (n-1)*(n*(m*d-u))^2 + m*(n-1)*(2*(n*(m*d-u))*s+n*t) +
      n*m*(m-1)*(s^2-t) := by
    unfold form
    grind
  rw [j,v]
  grind

def mse (xs : List Rat) (m d : Rat) :=
  loss xs m (m*d-m*xs.sum/xs.length) / m^2

theorem correction (xs : List Rat) (m d : Rat) (len : 2 ≤ xs.length) (pos : 0<m) :
    let n := (xs.length:Rat)
    n^2*(n-1)*m*(mse xs m d-d^2) =
      (n-m)*(n*sq xs-xs.sum^2) := by
  let n := (xs.length:Rat)
  have hn : 0<n := Rat.natCast_pos.mpr (by omega)
  have r := exact xs m (m*d-m*xs.sum/n) len
  have a := center n m d xs.sum (sq xs) hn
  rw [← r] at a
  have b : mse xs m d*m^2=loss xs m (m*d-m*xs.sum/n) :=
    Rat.div_mul_cancel (show m^2≠0 by simp only [ne_eq,Rat.pow_succ,Rat.pow_zero,Rat.mul_eq_zero]; grind)
  rw [← b] at a
  change n^2*(n-1)*m*(mse xs m d-d^2)=(n-m)*(n*sq xs-xs.sum^2)
  unfold n at *
  grind
end Sampling
#print axioms Sampling.correction

namespace Sampling

theorem nonnegSq (x : Rat) : 0 ≤ x^2 := by
  rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with h|h
  · have := Rat.mul_nonneg h h
    grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem upper (xs : List Rat) (m d b : Rat) (len : 2 ≤ xs.length)
    (pos : 0<m) (cap : m≤xs.length) (mass : sq xs ≤ 4*b) :
    let n := (xs.length:Rat)
    n^2*(n-1)*m*(mse xs m d-d^2) ≤ (n-m)*n*(4*b) := by
  have hn : 0<(xs.length:Rat) := Rat.natCast_pos.mpr (by omega)
  have t := nonnegSq xs.sum
  have x := Rat.mul_nonneg (show 0 ≤ (xs.length:Rat) by grind) (show 0 ≤ 4*b-sq xs by grind)
  have u : 0 ≤ (xs.length:Rat)*(4*b)-((xs.length:Rat)*sq xs-xs.sum^2) := by grind
  have v := Rat.mul_nonneg (show 0 ≤ (xs.length:Rat)-m by grind) u
  have r := correction xs m d len pos
  grind

theorem threshold (t q : Rat) (c : 1 ≤ t+q) :
    (1+t ≤ 5*q) ∨ (2*(1+t) ≤ 5*t) := by grind

theorem census (xs : List Rat) (d : Rat) (len : 2 ≤ xs.length) :
    mse xs xs.length d = d^2 := by
  have hn : 0<(xs.length:Rat) := Rat.natCast_pos.mpr (by omega)
  have h : (xs.length:Rat) ≠ 1 := by
    have y : 0 < ((xs.length-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
    have w : (xs.length:Rat) = ((xs.length-1:Nat):Rat)+1 := by
      conv => lhs; rw [show xs.length = xs.length-1+1 by omega]
      simp
    grind
  have r := correction xs xs.length d len hn
  have e : (xs.length:Rat)^2 * (xs.length-1:Rat) * xs.length *
      (mse xs xs.length d-d^2) = 0 := by grind
  simp only [Rat.mul_eq_zero,Rat.pow_succ,Rat.pow_zero] at e
  grind
end Sampling
#print axioms Sampling.upper
#print axioms Sampling.census

namespace Sampling
theorem baseline (d x y r : Rat) (bias : d^2 ≤ 4*y) (residual : x^2 ≤ 20*r) :
    (d+x)^2 ≤ 24*(y+r) := by
  have := nonnegSq (5*d-x)
  grind

theorem corrected (z d y r : Rat) (bias : d^2 ≤ 4*y) (variance : z-d^2 ≤ 20*r)
    (pos : 0 ≤ r) : z ≤ 24*(y+r) := by
  have := nonnegSq d
  grind
end Sampling
#print axioms Sampling.baseline
#print axioms Sampling.corrected
