import Update
namespace Update

def survival (x : Rat) : List Round → Rat
  | [] => 1
  | b::bs => (1-2*x*b.t*b.t)*survival x bs

theorem rangeSurvival (x : Rat) (bs : List Round) (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ survival x bs ∧ survival x bs ≤ 1 ∧ 1-survival x bs ≤ 2*x*budget bs := by
  induction bs with
  | nil => simp only [survival,budget]; grind
  | cons b bs ih =>
    have z := sq b.t
    have h := Rat.mul_nonneg b.lo (show 0 ≤ 1/2-b.t by have := b.hi; grind)
    have r := b.hi
    have k := Rat.mul_le_mul_of_nonneg_left hy z
    have a := Rat.mul_nonneg hx z
    have l := Rat.mul_nonneg (show 0 ≤ 1-2*x*b.t*b.t by grind) ih.1
    have j := Rat.mul_nonneg a ih.1
    have v := Rat.mul_le_mul_of_nonneg_left ih.2.1 a
    rw [survival,budget]
    grind

theorem exactStep (p t y c : Rat) (l : -1 ≤ y) (r : y ≤ 1) (hc : 0 ≤ c) :
    p+c*A p-c*t*t*A p*A p+(1+c*(1-2*p))*t*A p*y ≤
    step p (t*y)+c*A (step p (t*y)) := by
  have h := Rat.mul_nonneg (show 0 ≤ 1+y by grind) (show 0 ≤ 1-y by grind)
  have j := Rat.mul_nonneg hc (Rat.mul_nonneg (sq (t*A p)) h)
  unfold step A at *
  grind

theorem sharp (p x : Rat) (hx4 : 1/4 ≤ x) (bs : List Round) (hp : 0 < p) (hq : p < 1)
    (hx : 0 ≤ x) (hy : x ≤ 1) (ht : budget bs ≤ 1/4)
    (h : ∀ b ∈ bs, 2*x*b.t ≤ mean b) :
    p+(1-survival x bs)*A p ≤ terminal p bs := by
  induction bs generalizing p with
  | nil => simp only [survival,terminal]; grind
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at h
    rw [budget] at ht
    have z := sq b.t
    have hb : budget bs ≤ 1/4 := by grind
    let c := 1-survival x bs
    have rr := rangeSurvival x bs hx hy
    have hc : 0 ≤ c := by unfold c; grind
    have cc : c ≤ x/2 := by
      have := Rat.mul_le_mul_of_nonneg_left hb hx
      unfold c; grind
    let m := (1+c*(1-2*p))*b.t*A p
    let w := p+c*A p-c*b.t*b.t*A p*A p
    have k := averageAffine (fun y => terminal (step p (b.t*y)) bs)
      (-1) (-w) (-m) b.atoms (by
        intro i
        have v := move p hp hq b i
        have u := ih _ v.1 v.2 hb h.2
        have l := exactStep p b.t i.y c i.lo i.hi hc
        unfold w m c at *
        grind)
    rw [b.unit] at k
    have a := (bounds p (by grind) (by grind)).1
    have e := Rat.mul_nonneg hc (show 0 ≤ 1-p by grind)
    have f : 0 ≤ 1+c*(1-2*p) := by grind
    have g := Rat.mul_le_mul_of_nonneg_left h.1 (Rat.mul_nonneg (Rat.mul_nonneg f b.lo) a)
    have u := Rat.mul_nonneg hc (show 0 ≤ p by grind)
    have v := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ 4*x-p by grind)
    have j := Rat.mul_nonneg (Rat.mul_nonneg hc v) (Rat.mul_nonneg z a)
    have eq : A p = p*(1-p) := rfl
    unfold mean at g
    rw [survival,terminal]
    unfold w m c at *
    unfold A at *
    grind
theorem lowSlope (p x s c : Rat) (_hp : 0 ≤ p) (hq : p ≤ 1)
    (hx : 0 ≤ x) (hy : x ≤ 1/4) (hs : 0 ≤ s) (ht : s ≤ 1/4)
    (e : c=8/5*x*s) :
    0 ≤ 1+c*(1-2*p) ∧ 8/5*x+c/4 ≤ (1+c*(1-2*p))*2*x := by
  have a := Rat.mul_le_mul_of_nonneg_left ht hx
  have b := Rat.mul_nonneg hx hs
  have g : 0 ≤ c := by grind
  have v := Rat.mul_le_mul_of_nonneg_left hq g
  have u := Rat.mul_le_mul_of_nonneg_left (show 9/10 ≤ 1+c*(1-2*p) by grind) hx
  grind

theorem lowAux (p x : Rat) (bs : List Round) (hp : 0 < p) (hq : p < 1)
    (hx : 0 ≤ x) (hy : x ≤ 1/4) (ht : budget bs ≤ 1/4)
    (h : ∀ b ∈ bs, 2*x*b.t ≤ mean b) :
    p+8/5*x*budget bs*A p ≤ terminal p bs := by
  induction bs generalizing p with
  | nil => simp only [budget,terminal]; grind
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at h
    rw [budget] at ht
    have z := sq b.t
    have hb : budget bs ≤ 1/4 := by grind
    let c := 8/5*x*budget bs
    have hc : 0 ≤ c := by
      have := Rat.mul_nonneg hx (budgetPos bs)
      unfold c; grind
    let m := (1+c*(1-2*p))*b.t*A p
    let w := p+c*(1-b.t*b.t/4)*A p
    have k := averageAffine (fun y => terminal (step p (b.t*y)) bs)
      (-1) (-w) (-m) b.atoms (by
        intro i
        have v := move p hp hq b i
        have u := ih _ v.1 v.2 hb h.2
        have l := weakStep p b.t i.y c (by grind) (by grind) i.lo i.hi hc
        unfold w m c at *
        grind)
    rw [b.unit] at k
    have f := lowSlope p x (budget bs) c (by grind) (by grind) hx hy (budgetPos bs) hb rfl
    have a := (bounds p (by grind) (by grind)).1
    have g := Rat.mul_le_mul_of_nonneg_left h.1 (Rat.mul_nonneg (Rat.mul_nonneg f.1 b.lo) a)
    have j := Rat.mul_le_mul_of_nonneg_left f.2 (Rat.mul_nonneg z a)
    unfold mean at g
    rw [budget, terminal]
    unfold w m c at *
    grind

theorem low (p x : Rat) (bs : List Round) (hp : 0 < p) (hq : p < 1)
    (hx : 0 ≤ x) (hy : x ≤ 1/4) (ht : budget bs = 1/4)
    (h : ∀ b ∈ bs, 2*x*b.t ≤ mean b) :
    p+2/5*x*A p ≤ terminal p bs := by
  have k := lowAux p x bs hp hq hx hy (by grind) h
  rw [ht] at k
  grind

#print axioms low
#print axioms sharp
end Update
