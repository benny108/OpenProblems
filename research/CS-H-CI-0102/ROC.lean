import Init

/- Appendix L. A chord of the power curve and its use before a suffix.
   All quantities are rational. No divisions by atom probabilities. -/
namespace ROC

-- x, y and z denote F(a), F(b) and F(t) respectively.
theorem chord (a b t x y z q s : Rat)
    (ha : 0 < a) (hb : b < 1) (ht : a ≤ t) (hu : t ≤ b)
    (hx : x ≤ z) (hy : z ≤ y) (hz : y < 1) (hd : t ≤ z)
    (hq : 1 ≤ q) (hsize : b ≤ q*a) (hmiss : 1-x ≤ q*(1-y))
    (left : a*(z-t) ≤ t*(x-a))
    (right : (1-b)*(z-t) ≤ (1-t)*(y-b))
    (tail : (1-a)*(1-y) ≤ (1-b)*(1-x))
    (hs : 0 ≤ s) (hv : s ≤ 1) (split : t = (1-s)*a + s*b) :
    let h := (1-s)*x + s*y
    z-t ≤ q*(h-t) ∧ 1-h ≤ q*(1-z) := by
  have Q : 0 ≤ q := by grind
  have d : 0 ≤ z-t := by grind
  have f : 1-a ≤ q*(1-b) := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < 1-y by grind)
    have := Rat.mul_nonneg (show 0 ≤ 1-b by grind)
      (show 0 ≤ q*(1-y)-(1-x) by grind)
    grind
  have l : z-t ≤ q*(x-a) := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < t by grind)
    have := Rat.mul_nonneg Q (show 0 ≤ t*(x-a)-a*(z-t) by grind)
    have := Rat.mul_nonneg (show 0 ≤ q*a-t by grind) d
    grind
  have r : z-t ≤ q*(y-b) := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < 1-t by grind)
    have := Rat.mul_nonneg Q (show 0 ≤ (1-t)*(y-b)-(1-b)*(z-t) by grind)
    have := Rat.mul_nonneg (show 0 ≤ q*(1-b)-(1-t) by grind) d
    grind
  have ll := Rat.mul_nonneg (show 0 ≤ 1-s by grind) (show 0 ≤ q*(x-a)-(z-t) by grind)
  have rr := Rat.mul_nonneg hs (show 0 ≤ q*(y-b)-(z-t) by grind)
  have id := congrArg (fun u => q*u) split
  have up := Rat.mul_nonneg Q (show 0 ≤ y-z by grind)
  have low := Rat.mul_nonneg hs (show 0 ≤ y-x by grind)
  grind

structure Cell where
  p : Rat -- suffix null probability
  r : Rat -- suffix alternative probability
  a : Rat -- conditional size
  f : Rat -- original conditional power
  h : Rat -- new conditional power
  hr : 0 ≤ r

def total (f : Cell → Rat) : List Cell → Rat
  | [] => 0
  | c::cs => f c + total f cs

def ordered (cs : List Cell) :=
  ∀ c ∈ cs, ∀ d ∈ cs, 0 ≤ (c.r*d.p-c.p*d.r)*(c.a-d.a)

theorem cross (c : Cell) (cs : List Cell)
    (o : ∀ d ∈ cs, 0 ≤ (c.r*d.p-c.p*d.r)*(c.a-d.a)) :
    0 ≤ c.r*c.a*total Cell.p cs - c.p*c.a*total Cell.r cs
        + c.p*total (fun d => d.r*d.a) cs - c.r*total (fun d => d.p*d.a) cs := by
  induction cs with
  | nil => simp only [total]; grind
  | cons d ds ih =>
    have h := o d (by simp)
    have g := ih (fun e he => o e (by simp [he]))
    simp only [total]
    grind

theorem covariance (cs : List Cell) (o : ordered cs) :
    total Cell.r cs * total (fun c => c.p*c.a) cs ≤
    total Cell.p cs * total (fun c => c.r*c.a) cs := by
  induction cs with
  | nil => simp [total]
  | cons c ds ih =>
    have h := cross c ds (fun d hd => o c (by simp) d (by simp [hd]))
    have g := ih (fun d hd e he => o d (by simp [hd]) e (by simp [he]))
    simp only [total]
    grind

def approx (q : Rat) (c : Cell) :=
  c.f-c.a ≤ q*(c.h-c.a) ∧ 1-c.h ≤ q*(1-c.f)

theorem average (q : Rat) (cs : List Cell) (h : ∀ c ∈ cs, approx q c) :
    let a := total (fun c => c.r*c.a) cs
    let f := total (fun c => c.r*c.f) cs
    let b := total (fun c => c.r*c.h) cs
    let w := total Cell.r cs
    f-a ≤ q*(b-a) ∧ w-b ≤ q*(w-f) := by
  induction cs with
  | nil => simp only [total]; grind
  | cons c ds ih =>
    obtain ⟨l,r⟩ := h c (by simp)
    obtain ⟨g,m⟩ := ih (fun d hd => h d (by simp [hd]))
    have hl := Rat.mul_nonneg c.hr (show 0 ≤ q*(c.h-c.a)-(c.f-c.a) by grind)
    have hr := Rat.mul_nonneg c.hr (show 0 ≤ q*(1-c.f)-(1-c.h) by grind)
    simp only [total]
    grind

theorem suffix (q : Rat) (cs : List Cell) (hq : 1 ≤ q)
    (hp : total Cell.p cs = 1) (hr : total Cell.r cs = 1)
    (o : ordered cs) (h : ∀ c ∈ cs, approx q c) :
    let t := total (fun c => c.p*c.a) cs
    let f := total (fun c => c.r*c.f) cs
    let b := total (fun c => c.r*c.h) cs
    f-t ≤ q*(b-t) ∧ 1-b ≤ q*(1-f) := by
  have e := covariance cs o
  rw [hp, hr] at e
  have k := Rat.mul_nonneg (show 0 ≤ q-1 by grind)
    (show 0 ≤ total (fun c => c.r*c.a) cs - total (fun c => c.p*c.a) cs by grind)
  obtain ⟨g,m⟩ := average q cs h
  grind

#print axioms chord
#print axioms covariance
#print axioms suffix
end ROC
