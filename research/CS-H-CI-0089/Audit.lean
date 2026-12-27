-- Bin Huang (@benny108) with OpenAI Codex. CS-H-CI-0089.
namespace Audit
-- Given posterior weights a,b, r unseen eligible positions, predict unseen flips by z.
def risk (a b : Rat) : Nat → Rat → Rat
  | 0,z => z*z
  | r+1,z => (a*risk (a+1) b r (z-1) + b*risk a (b+1) r z)/(a+b)

def form (a b r z : Rat) :=
  let s := a+b
  ((s*z-r*a)^2*(s+1) + r*a*b*(s+r))/(s^2*(s+1))

theorem step (a b r z : Rat) (h : 0<a+b) :
    (a*form (a+1) b r (z-1)+b*form a (b+1) r z)/(a+b) = form a b (r+1) z := by
  unfold form
  simp only [show a+1+b=a+b+1 by grind,show a+(b+1)=a+b+1 by grind]
  have h1 : (a+b+1)^2*(a+b+1+1) ≠ 0 := by simp only [ne_eq, Rat.pow_succ, Rat.pow_zero, Rat.mul_eq_zero]; grind
  have h2 : (a+b)^2*(a+b+1) ≠ 0 := by simp only [ne_eq, Rat.pow_succ, Rat.pow_zero, Rat.mul_eq_zero]; grind
  have clear (x y z t d e : Rat) (hd : d ≠ 0) (he : e ≠ 0) (ht : t ≠ 0)
      (hxy : (a*x+b*y)*e=z*d*t) : (a*(x/d)+b*(y/d))/t=z/e := by
    have q : (a*(x/d)+b*(y/d))/t=(a*x+b*y)/(d*t) := by
      have : d*t ≠ 0 := by simp [ne_eq,Rat.mul_eq_zero,hd,ht]
      grind
    rw [q]
    have : d*t ≠ 0 := by simp [ne_eq,Rat.mul_eq_zero,hd,ht]
    grind
  apply clear _ _ _ _ _ _ h1 h2 (by grind)
  grind

theorem exactRisk (r : Nat) (a b z : Rat) (h : 0<a+b) :
    risk a b r z = form a b r z := by
  induction r generalizing a b z with
  | zero =>
    simp only [risk,form]
    have h2 : (a+b)^2*(a+b+1) ≠ 0 := by
      simp only [ne_eq,Rat.pow_succ,Rat.pow_zero,Rat.mul_eq_zero]
      grind
    grind
  | succ r ih =>
    rw [risk,ih _ _ _ (by grind),ih _ _ _ (by grind),step _ _ _ _ h]
    simp

-- Sum of the posterior products (x+1)(n-x+1), x=0,...,n.
def diag : Nat → Nat → Nat
  | 0,b => b
  | n+1,b => (n+2)*b + diag n (b+1)

theorem products (n b : Nat) :
    6*diag n b = (n+1)*(n+2)*(3*b+n) := by
  induction n generalizing b with
  | zero => simp [diag]; grind
  | succ n ih =>
    rw [diag]
    have := ih (b+1)
    grind

theorem gap (B h t : Rat) :
    (B-h)*(t+2)^2 - (B-t)*(h+2)*(t+2) + (B+2)*(h-t)*(h+2)
      = (B+2)*(h-t)^2 := by grind
end Audit
#print axioms Audit.exactRisk
#print axioms Audit.products
#print axioms Audit.gap
