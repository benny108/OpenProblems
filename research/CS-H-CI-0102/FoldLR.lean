import Init

/- Appendix K. Determinants for the majority count kernel and its mixtures.
   Fix two ordered output columns. Rows are indexed by the number of
   forced positive signs. The algebra uses no division by cell masses. -/
namespace FoldLR

structure Row where
  lo : Rat
  hi : Rat

def det (u v : Row) := u.lo*v.hi-u.hi*v.lo
def mix (t : Rat) (u v : Row) : Row :=
  ⟨(1-t)*u.lo+t*v.lo, (1-t)*u.hi+t*v.hi⟩
def ordered (K : Nat → Row) := ∀ i j : Nat, i ≤ j → 0 ≤ det (K i) (K j)

theorem mixLeft (a b c : Row) (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h : 0 ≤ det a c) (k : 0 ≤ det b c) : 0 ≤ det (mix t a b) c := by
  have e : det (mix t a b) c = (1-t)*det a c+t*det b c := by
    unfold mix det
    grind
  rw [e]
  exact Rat.add_nonneg (Rat.mul_nonneg (by grind) h) (Rat.mul_nonneg ht k)

theorem mixRight (a b c : Row) (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h : 0 ≤ det a b) (k : 0 ≤ det a c) : 0 ≤ det a (mix t b c) := by
  have e : det a (mix t b c) = (1-t)*det a b+t*det a c := by
    unfold mix det
    grind
  rw [e]
  exact Rat.add_nonneg (Rat.mul_nonneg (by grind) h) (Rat.mul_nonneg ht k)

def applyBias (t : Rat) (K : Nat → Row) (r : Nat) :=
  mix t (K r) (K (r+1))

theorem preserve (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1)
    (K : Nat → Row) (h : ordered K) : ordered (applyBias t K) := by
  intro i j e
  by_cases f : i=j
  · subst j
    unfold det
    grind
  apply mixLeft _ _ _ t ht hu
  · exact mixRight _ _ _ t ht hu (h i j e) (h i (j+1) (by omega))
  · exact mixRight _ _ _ t ht hu (h (i+1) j (by omega)) (h (i+1) (j+1) (by omega))

def integrate : List Rat → (Nat → Row) → Nat → Row
  | [], K => K
  | t::ts, K => applyBias t (integrate ts K)

theorem integrateOrdered (ts : List Rat) (bounds : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1)
    (K : Nat → Row) (h : ordered K) : ordered (integrate ts K) := by
  induction ts with
  | nil => exact h
  | cons t ts ih =>
    obtain ⟨l,r⟩ := bounds t (by simp)
    exact preserve t l r _ (ih (fun u hu => bounds u (by simp [hu])))

theorem increase (ts : List Rat) (bounds : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1)
    (K : Nat → Row) (h : ordered K) (a b : Rat) (e : a ≤ b) (i : Nat) :
    0 ≤ det (integrate (a::ts) K i) (integrate (b::ts) K i) := by
  have f : ∀ u v : Row, det (mix a u v) (mix b u v) = (b-a)*det u v := by
    intro u v
    unfold det mix
    grind
  simp only [integrate,applyBias,f]
  exact Rat.mul_nonneg (by grind) (integrateOrdered ts bounds K h i (i+1) (by omega))

-- A,B are falling factorials at k and n-k. C,D are their analogues
-- at a larger k. 0 <= x <= y are the two distances from n/2.
def nextMass (m x A B : Rat) := m*(A+B)+x*(A-B)

theorem adjacent (A B C D m x y : Rat)
    (e : 0 ≤ x) (f : x ≤ y) (g : 0 ≤ A+B)
    (h : D ≤ C) (k : A*D ≤ B*C) :
    0 ≤ det ⟨A+B,C+D⟩ ⟨nextMass m x A B,nextMass m y C D⟩ := by
  have p := Rat.mul_nonneg (show 0 ≤ y-x by grind)
    (Rat.mul_nonneg g (show 0 ≤ C-D by grind))
  have q := Rat.mul_nonneg e (show 0 ≤ B*C-A*D by grind)
  unfold nextMass det
  grind

#print axioms adjacent
#print axioms increase
def fall (k : Nat) : Nat → Rat
  | 0 => 1
  | r+1 => fall k r * (↑k - ↑r)

theorem support (k r : Nat) :
    (r ≤ k → 0 < fall k r) ∧ (k < r → fall k r = 0) := by
  induction r with
  | zero => simp [fall]; decide
  | succ r ih =>
    rw [fall]
    constructor
    · intro h
      have e : (r:Rat) < ↑k := Rat.natCast_lt_natCast.mpr (by omega)
      exact Rat.mul_pos (ih.1 (by omega)) (by grind)
    · intro h
      by_cases t : k=r
      · subst k; grind
      rw [ih.2 (by omega)]
      grind

theorem nn (k r : Nat) : 0 ≤ fall k r := by
  have := support k r
  grind

theorem larger (k l r : Nat) (h : k ≤ l) : fall k r ≤ fall l r := by
  induction r with
  | zero => simp [fall]
  | succ r ih =>
    by_cases e : k < r+1
    · rw [(support k _).2 e]
      exact nn _ _
    rw [fall,fall]
    have a : (r:Rat) ≤ ↑k := Rat.natCast_le_natCast.mpr (by omega)
    have b : (k:Rat) ≤ ↑l := Rat.natCast_le_natCast.mpr h
    have c := Rat.mul_le_mul_of_nonneg_left
      (show (k:Rat)-↑r ≤ ↑l-↑r by grind) (nn k r)
    have d := Rat.mul_le_mul_of_nonneg_right ih (show (0:Rat) ≤ ↑l-↑r by grind)
    grind

def mass (n k r : Nat) := fall k r + fall (n-k) r
def kernel (n k l r : Nat) : Row := ⟨mass n k r,mass n l r⟩

theorem recMass (n k r : Nat) (h : k ≤ n) :
    mass n k (r+1) = nextMass ((n:Rat)/2-↑r) ((k:Rat)-↑n/2) (fall k r) (fall (n-k) r) := by
  have t : ((n-k:Nat):Rat) + ↑k = ↑n := by
    rw [← Rat.natCast_add,Nat.sub_add_cancel h]
  unfold mass nextMass
  rw [fall,fall]
  have := congrArg (fun z => z*fall (n-k) r) t
  grind

theorem kernelStep (n k l r : Nat) (a : n ≤ k+k) (b : k ≤ l) (c : l ≤ n) :
    0 ≤ det (kernel n k l r) (kernel n k l (r+1)) := by
  have p : (n:Rat) ≤ ↑k+↑k := by rw [← Rat.natCast_add]; exact Rat.natCast_le_natCast.mpr a
  have q : (k:Rat) ≤ ↑l := Rat.natCast_le_natCast.mpr b
  have t := larger (n-l) l r (by omega)
  have u := Rat.mul_le_mul_of_nonneg_left (larger (n-l) (n-k) r (by omega)) (nn k r)
  have v := Rat.mul_le_mul_of_nonneg_right (larger k l r b) (nn (n-k) r)
  unfold kernel
  rw [recMass n k r (by omega),recMass n l r c]
  exact adjacent _ _ _ _ _ _ _ (by grind) (by grind)
    (Rat.add_nonneg (nn _ _) (nn _ _)) t (by grind)

theorem chain (u v w : Row) (a : 0 ≤ det u v) (b : 0 ≤ det v w)
    (c : 0 < v.hi) (d : 0 ≤ u.hi) (e : 0 ≤ w.hi) : 0 ≤ det u w := by
  have p := Rat.mul_nonneg a e
  have q := Rat.mul_nonneg b d
  apply Rat.le_of_mul_le_mul_left _ c
  unfold det at *
  grind

theorem kernelOrdered (n k l : Nat) (a : n ≤ k+k) (b : k ≤ l) (c : l ≤ n) :
    ordered (kernel n k l) := by
  intro i j
  induction j with
  | zero =>
    intro h
    have : i=0 := by omega
    subst i
    unfold det; grind
  | succ j ih =>
    intro h
    by_cases t : i = j+1
    · rw [t]; unfold det; grind
    by_cases u : j ≤ l
    · apply chain _ (kernel n k l j) _ (ih (by omega)) (kernelStep n k l j a b c)
      · change 0 < fall l j+fall (n-l) j
        have := (support l j).1 u
        have := nn (n-l) j
        grind
      · exact Rat.add_nonneg (nn _ _) (nn _ _)
      · exact Rat.add_nonneg (nn _ _) (nn _ _)
    · unfold det kernel mass
      simp only [(support k (j+1)).2 (by omega), (support l (j+1)).2 (by omega),
        (support (n-k) (j+1)).2 (by omega), (support (n-l) (j+1)).2 (by omega)]
      grind

def scaled (K : Nat → Row) (z : Nat → Rat) (x y : Rat) (r : Nat) : Row :=
  ⟨z r*x*(K r).lo,z r*y*(K r).hi⟩

theorem rescale (K : Nat → Row) (h : ordered K) (z : Nat → Rat) (x y : Rat)
    (hz : ∀ i, 0 ≤ z i) (hx : 0 ≤ x) (hy : 0 ≤ y) : ordered (scaled K z x y) := by
  intro i j e
  have p := Rat.mul_nonneg (Rat.mul_nonneg (hz i) (hz j)) (Rat.mul_nonneg hx hy)
  have q := Rat.mul_nonneg p (h i j e)
  unfold scaled det at *
  grind

theorem foldedStep (n k l : Nat) (a : n ≤ k+k) (b : k ≤ l) (c : l ≤ n)
    (ts : List Rat) (bounds : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1)
    (z : Nat → Rat) (x y : Rat) (hz : ∀ i, 0 ≤ z i) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (u v : Rat) (e : u ≤ v) :
    0 ≤ det (integrate (u::ts) (scaled (kernel n k l) z x y) 0)
      (integrate (v::ts) (scaled (kernel n k l) z x y) 0) :=
  increase ts bounds _ (rescale _ (kernelOrdered n k l a b c) z x y hz hx hy) u v e 0

#print axioms kernelOrdered
#print axioms foldedStep
end FoldLR

namespace FoldLR
-- a is the design size and p the event probability. For a fixed level,
-- s = alpha/a below the knot and s = (1-alpha)/(1-a) above it.
def chord (high : Bool) (s p : Rat) : Rat :=
  if high then 1-s*(1-p) else s*p

theorem level (high : Bool) (s a p : Rat) (hs : 0 ≤ s) (hp : p ≤ a) :
    chord high s p ≤ chord high s a := by
  have h := Rat.mul_nonneg hs (show 0 ≤ a-p by grind)
  cases high <;> simp only [chord] <;> grind

theorem gain (high : Bool) (s a p c : Rat)
    (hs : 0 ≤ s) (hc : 0 ≤ c)
    (left : c*a ≤ p-a) (right : c*(1-a) ≤ p-a) :
    let α := chord high s a
    α + c*α*(1-α) ≤ chord high s p := by
  have ssl := Rat.mul_nonneg hs (show 0 ≤ p-a-c*a by grind)
  have ssr := Rat.mul_nonneg hs (show 0 ≤ p-a-c*(1-a) by grind)
  have sq (x : Rat) : 0 ≤ x*x := by
    by_cases e : 0 ≤ x
    · exact Rat.mul_nonneg e e
    · have h := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
      grind
  have h₁ := Rat.mul_nonneg hc (sq (s*a))
  have h₂ := Rat.mul_nonneg hc (sq (s*(1-a)))
  cases high <;> simp only [chord] <;> grind

#print axioms level
#print axioms gain
end FoldLR
