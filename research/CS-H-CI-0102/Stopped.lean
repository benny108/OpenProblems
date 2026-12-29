import Init

/- Appendix R. No-hit probabilities, followed by a risk bound for arbitrary
   randomized rules on raw assignments and labels. All probabilities in
   this file are rational. Entries in a witness vector are signed gaps. -/
namespace Stopped

def inside (r : Nat) (s : Int) : Prop := -(r:Int) < s ∧ s < (r:Int)
instance (r : Nat) (s : Int) : Decidable (inside r s) := by
  unfold inside; infer_instance

-- A walk still inside after n more steps must also be inside now.
def survive (r : Nat) : Nat → Int → Rat
  | 0, s => if inside r s then 1 else 0
  | n+1, s => if inside r s then
      (survive r n (s+1) + survive r n (s-1))/2 else 0

theorem rangeSurvive (r n : Nat) (s : Int) :
    0 ≤ survive r n s ∧ survive r n s ≤ 1 := by
  induction n generalizing s with
  | zero => rw [survive]; split <;> grind
  | succ n ih =>
    have := ih (s+1)
    have := ih (s-1)
    rw [survive]; split <;> grind

theorem stopped {r n : Nat} {s : Int} (h : ¬inside r s) :
    survive r n s = 0 := by
  cases n <;> simp [survive,h]

-- The quadratic potential decreases by one per active step.
theorem potential (r n : Nat) (s : Int) (lo : -(r:Int) ≤ s) (hi : s ≤ (r:Int)) :
    (n:Rat) * survive r n s ≤ (r:Rat)*r - (s:Rat)*s := by
  have nonneg (t : Int) (a : -(r:Int) ≤ t) (b : t ≤ (r:Int)) :
      (0:Rat) ≤ (r:Rat)*r-(t:Rat)*t := by
    have l := Rat.intCast_le_intCast.mpr a
    have u := Rat.intCast_le_intCast.mpr b
    simp only [Rat.intCast_neg,Rat.intCast_natCast] at l u
    have := Rat.mul_nonneg (show (0:Rat) ≤ (r:Rat)-t by grind)
      (show (0:Rat) ≤ (r:Rat)+t by grind)
    grind
  induction n generalizing s with
  | zero => have := nonneg s lo hi; grind
  | succ n ih =>
    by_cases h : inside r s
    · have y := h
      unfold inside at y
      have p := ih (s+1) (by omega) (by omega)
      have m := ih (s-1) (by omega) (by omega)
      have b := (rangeSurvive r (n+1) s).2
      rw [survive,ite_eq_left h] at b ⊢
      simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_one] at p m
      grind
    · have := nonneg s lo hi; rw [stopped h]; grind

def block (r : Nat) := 2*r*r

theorem half {r : Nat} (hr : 0 < r) (s : Int) :
    survive r (block r) s ≤ 1/2 := by
  by_cases h : inside r s
  · unfold inside at h
    have e := potential r (block r) s (by omega) (by omega)
    have pos : (0:Rat) < (block r:Rat) :=
      Rat.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) hr) hr)
    apply Rat.le_of_mul_le_mul_left _ pos
    have z : (0:Rat) ≤ (s:Rat)*s := by
      by_cases k : 0 ≤ (s:Rat)
      · exact Rat.mul_nonneg k k
      · have y : 0 ≤ -(s:Rat) := by grind
        have := Rat.mul_nonneg y y
        grind
    simp only [block,Rat.natCast_mul] at e ⊢
    grind
  · rw [stopped h]; grind

theorem extra (r k n : Nat) (s : Int) (c : Rat)
    (h : ∀ t, survive r k t ≤ c) :
    survive r (k+n) s ≤ c * survive r n s := by
  induction n generalizing s with
  | zero =>
    by_cases a : inside r s
    · simpa [survive,a] using h s
    · rw [stopped a,stopped a]; grind
  | succ n ih =>
    have p := ih (s+1)
    have m := ih (s-1)
    rw [← Nat.add_assoc]
    simp only [survive]
    split <;> grind

theorem blocks {r : Nat} (hr : 0 < r) (j n : Nat) (s : Int) :
    survive r (block r*j+n) s ≤ (1/2:Rat)^j := by
  induction j with
  | zero => simpa using (rangeSurvive r n s).2
  | succ j ih =>
    have d := extra r (block r) (block r*j+n) s (1/2) (half hr)
    rw [Nat.mul_succ, Nat.add_comm (block r*j), Nat.add_assoc, Rat.pow_succ]
    grind

theorem geometric {r : Nat} (hr : 0 < r) (n : Nat) (s : Int) :
    survive r n s ≤ (1/2:Rat)^(n / block r) := by
  have h := blocks hr (n / block r) (n % block r) s
  rw [Nat.div_add_mod] at h
  exact h

abbrev Gaps := List Int
def legal (xs : Gaps) : Prop := ∀ x ∈ xs, -1 ≤ x ∧ x ≤ 1
def zeros (n : Nat) : Gaps := List.replicate n 0

theorem legalZeros (n : Nat) : legal (zeros n) := by
  intro x h
  have := List.eq_of_mem_replicate h
  omega

theorem addGap {xs : Gaps} {x : Int} (h : -1 ≤ x ∧ x ≤ 1) (v : legal xs) :
    legal (x::xs) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|m
  · exact h
  · exact v z m

theorem sumZeros (n : Nat) : (zeros n).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => change (0 :: zeros n).sum = 0; simp [ih]

-- The expectation of a raw-data rule on the centered subfamily has
-- the midpoint property at every coordinate, even with a fixed suffix.
def midpoint (F : Gaps → Rat) : Prop :=
  ∀ a b : Gaps, F (a ++ 0::b) = (F (a ++ 1::b) + F (a ++ (-1)::b))/2

theorem shift {F : Gaps → Rat} (h : midpoint F) (x : Int) :
    midpoint (fun u => F (x::u)) :=
  fun a b => h (x::a) b

-- An active coordinate splits into two deterministic gap choices.
-- At the first hit, the entire unvisited suffix has zero gaps.
theorem oneGroup (r n : Nat) (s : Int) (F : Gaps → Rat) (p : Rat)
    (mid : midpoint F)
    (nn : ∀ u, legal u → u.length = n → 0 ≤ F u)
    (power : ∀ u, legal u → u.length = n →
      ¬ inside r (s + u.sum) → p ≤ F u) :
    (1 - survive r n s)*p ≤ F (zeros n) := by
  induction n generalizing F s with
  | zero =>
    by_cases h : inside r s
    · have := nn [] (by simp [legal]) rfl
      simp [survive,h,zeros]; grind
    · have := power [] (by simp [legal]) rfl (by simpa using h)
      simp [survive,h,zeros]; grind
  | succ n ih =>
    by_cases h : inside r s
    · have step (x : Int) (hx : -1 ≤ x ∧ x ≤ 1) :
          (1 - survive r n (s+x))*p ≤ F (x :: zeros n) := by
        apply ih (s+x) (fun u => F (x::u)) (shift mid x)
        · intro u v len
          exact nn _ (addGap hx v) (by simp [len])
        · intro u v len hu
          apply power _ (addGap hx v) (by simp [len])
          simpa [Int.add_assoc] using hu
      have a := step 1 (by decide)
      have b := step (-1) (by decide)
      rw [← Int.sub_eq_add_neg] at b
      have e : F (zeros (n+1)) = (F (1::zeros n)+F ((-1)::zeros n))/2 :=
        mid [] (zeros n)
      rw [survive,ite_eq_left h,e]
      grind
    · have b := power _ (legalZeros (n+1)) (by simp [zeros]) (by simpa [sumZeros] using h)
      rw [stopped h]; grind

structure Group where
  n : Nat
  r : Nat
  positive : 0 < r
  feasible : r ≤ n

abbrev Panel := List Group

def fair : Panel → Gaps
  | [] => []
  | g::gs => zeros g.n ++ fair gs

theorem joined {u v : Gaps} (a : legal u) (b : legal v) : legal (u++v) := by
  intro x h
  rcases List.mem_append.mp h with h|h
  · exact a x h
  · exact b x h

theorem legalFair (gs : Panel) : legal (fair gs) := by
  induction gs with
  | nil => simp [fair,legal]
  | cons g gs ih => exact joined (legalZeros g.n) ih

inductive Witness : Panel → Gaps → Prop where
  | nil : Witness [] []
  | cons {g : Group} {gs : Panel} {u v : Gaps} :
      legal u → u.length = g.n → ¬ inside g.r u.sum →
      Witness gs v → Witness (g::gs) (u++v)

def overlap : Panel → Rat
  | [] => 1
  | g::gs => (1 - survive g.r g.n 0) * overlap gs

def loss : Panel → Rat
  | [] => 0
  | g::gs => (1/2:Rat)^(g.n / block g.r) + loss gs

theorem productBound (gs : Panel) :
    0 ≤ overlap gs ∧ overlap gs ≤ 1 ∧ 1 - loss gs ≤ overlap gs := by
  induction gs with
  | nil => simp only [loss,overlap]; grind
  | cons g gs ih =>
    have r := rangeSurvive g.r g.n 0
    have e := geometric g.positive g.n 0
    have a := Rat.mul_nonneg (show 0 ≤ 1 - survive g.r g.n 0 by grind) ih.1
    have b := Rat.mul_nonneg r.1 ih.1
    have c := Rat.mul_nonneg r.1 (show 0 ≤ 1 - overlap gs by grind)
    simp only [loss,overlap]
    grind

theorem domination (gs : Panel) (F : Gaps → Rat) (p : Rat)
    (mid : midpoint F)
    (nn : ∀ u, legal u → 0 ≤ F u)
    (power : ∀ u, Witness gs u → p ≤ F u) :
    overlap gs * p ≤ F (fair gs) := by
  induction gs generalizing F with
  | nil =>
    have := power [] .nil
    simp only [overlap,fair]; grind
  | cons g gs ih =>
    rw [overlap, fair, Rat.mul_assoc]
    apply oneGroup g.r g.n 0 (fun u => F (u ++ fair gs)) (overlap gs * p)
    · intro a b
      simpa only [List.append_assoc,List.cons_append] using mid a (b ++ fair gs)
    · exact fun u hu _ => nn _ (joined hu (legalFair gs))
    · intro u hu len hit
      apply ih (fun v => F (u++v))
      · intro a b
        simpa only [List.append_assoc] using mid (u++a) b
      · exact fun v hv => nn _ (joined hu hv)
      · exact fun v hv => power _ (.cons hu len (by simpa using hit) hv)

-- A pair stores the label probabilities on the minus and plus sides.
-- Each observation is (chosen side is plus, binary label).
abbrev Pair := Rat × Rat
abbrev World := List Pair
abbrev Obs := Bool × Bool
abbrev Rule := List Obs → Rat
def valid (a : Pair) := 0 ≤ a.1 ∧ a.1 ≤ 1 ∧ 0 ≤ a.2 ∧ a.2 ≤ 1
def gap (a : Pair) := a.2 - a.1

def draw (a : Pair) (f : Obs → Rat) : Rat :=
  ((1-a.1)*f (false,false) + a.1*f (false,true) +
   (1-a.2)*f (true,false) + a.2*f (true,true))/2

def reject : World → Rule → Rat
  | [], f => f []
  | a::as', f => draw a (fun o => reject as' (fun os => f (o::os)))

def randomRule (f : Rule) : Prop := ∀ os, 0 ≤ f os ∧ f os ≤ 1
def center (x : Int) : Pair := ((1-(x:Rat))/2, (1+(x:Rat))/2)
def prob (f : Rule) (xs : Gaps) := reject (xs.map center) f

theorem exactGap (x : Int) : gap (center x) = (x:Rat) := by
  simp only [gap,center]; grind

theorem legalCenter {x : Int} (hx : -1 ≤ x ∧ x ≤ 1) : valid (center x) := by
  have a := Rat.intCast_le_intCast.mpr hx.1
  have b := Rat.intCast_le_intCast.mpr hx.2
  simp only [Rat.intCast_neg,Rat.intCast_one] at a b
  simp only [center,valid]
  grind

theorem validWorld {xs : Gaps} (v : legal xs) : ∀ a ∈ xs.map center, valid a := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact legalCenter (v x hx)

theorem probBounds {f : Rule} (h : randomRule f) (xs : Gaps) (v : legal xs) :
    0 ≤ prob f xs ∧ prob f xs ≤ 1 := by
  induction xs generalizing f with
  | nil => exact h []
  | cons x xs ih =>
    have q (o : Obs) : 0 ≤ prob (fun os => f (o::os)) xs ∧ prob (fun os => f (o::os)) xs ≤ 1 :=
      ih (fun os => h (o::os)) (fun t ht => v t (by simp [ht]))
    obtain ⟨a,b,c,d⟩ := legalCenter (v x (by simp))
    have b' : 0 ≤ 1-(center x).1 := by grind
    have d' : 0 ≤ 1-(center x).2 := by grind
    have u := Rat.mul_nonneg b' (q (false,false)).1
    have := Rat.mul_le_mul_of_nonneg_left (q (false,false)).2 b'
    have w := Rat.mul_nonneg a (q (false,true)).1
    have := Rat.mul_le_mul_of_nonneg_left (q (false,true)).2 a
    have y := Rat.mul_nonneg d' (q (true,false)).1
    have := Rat.mul_le_mul_of_nonneg_left (q (true,false)).2 d'
    have z := Rat.mul_nonneg c (q (true,true)).1
    have := Rat.mul_le_mul_of_nonneg_left (q (true,true)).2 c
    change 0 ≤ draw (center x) (fun o => prob (fun os => f (o::os)) xs) ∧
      draw (center x) (fun o => prob (fun os => f (o::os)) xs) ≤ 1
    unfold draw
    grind

theorem nonneg {f : Rule} (h : randomRule f) (xs : Gaps) (v : legal xs) :
    0 ≤ prob f xs := (probBounds h xs v).1

theorem drawMid (a : Pair) (f g h : Obs → Rat)
    (m : ∀ o, f o = (g o + h o)/2) :
    draw a f = (draw a g + draw a h)/2 := by
  simp only [draw,m]
  grind

theorem rawMid (f : Rule) : midpoint (prob f) := by
  intro a b
  induction a generalizing f with
  | nil =>
    simp only [List.nil_append,prob,List.map_cons,reject,draw,center,
      Rat.intCast_neg,Rat.intCast_zero,Rat.intCast_one]
    grind
  | cons x a ih =>
    simp only [List.cons_append,prob,List.map_cons,reject]
    apply drawMid
    exact fun o => ih (fun os => f (o::os))

-- Integer total thresholds r allow arbitrary rational gaps at each pair.
-- A lower bound for this class also holds for any smaller thresholds d.
inductive Net : Panel → World → Prop where
  | nil : Net [] []
  | cons {g : Group} {gs : Panel} {u v : World} :
      (∀ a ∈ u, valid a) → u.length = g.n →
      ((u.map gap).sum ≤ -(g.r:Rat) ∨ (g.r:Rat) ≤ (u.map gap).sum) →
      Net gs v → Net (g::gs) (u++v)

theorem netSum (xs : Gaps) :
    ((xs.map center).map gap).sum = (xs.sum:Rat) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,exactGap,ih,Rat.intCast_add]

theorem eligible {gs : Panel} {xs : Gaps} (w : Witness gs xs) :
    Net gs (xs.map center) := by
  induction w with
  | nil => exact .nil
  | @cons g gs u v legalU len hit _ ih =>
    rw [List.map_append]
    apply Net.cons (validWorld legalU) (by simpa using len) _ ih
    rw [netSum]
    unfold inside at hit
    have d : u.sum ≤ -(g.r:Int) ∨ (g.r:Int) ≤ u.sum := by omega
    rcases d with a|b
    · left
      simpa only [Rat.intCast_neg,Rat.intCast_natCast] using Rat.intCast_le_intCast.mpr a
    · right
      simpa only [Rat.intCast_natCast] using Rat.intCast_le_intCast.mpr b

def zeroNull (gs : Panel) (w : World) : Prop :=
  w.length = (fair gs).length ∧ ∀ a ∈ w, valid a ∧ gap a = 0

theorem feasibleNull (gs : Panel) : zeroNull gs ((fair gs).map center) := by
  refine ⟨List.length_map _,?_⟩
  intro a ha
  have good := validWorld (legalFair gs) a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have allZero (ys : Panel) (t : Int) (ht : t ∈ fair ys) : t = 0 := by
    induction ys with
    | nil => simp [fair] at ht
    | cons g ys ih =>
      rcases List.mem_append.mp ht with u|v
      · exact List.eq_of_mem_replicate u
      · exact ih v
  exact ⟨good,by rw [exactGap,allZero gs x hx]; simp⟩

-- s and t bound size and miss probability. No independence, symmetry
-- or monotonicity is required of the decision as a function of the data.
def controls (gs : Panel) (f : Rule) (s t : Rat) : Prop :=
  randomRule f ∧ 0 ≤ t ∧
  (∀ w, zeroNull gs w → reject w f ≤ s) ∧
  (∀ w, Net gs w → 1 - reject w f ≤ t)

theorem powerBound {gs : Panel} {f : Rule} {s t : Rat} (h : controls gs f s t) :
    overlap gs * (1-t) ≤ s := by
  have p (u : Gaps) (w : Witness gs u) : 1-t ≤ prob f u := by
    have := h.2.2.2 _ (eligible w)
    unfold prob
    grind
  have d := domination gs (prob f) (1-t) (rawMid f) (nonneg h.1) p
  exact Rat.le_trans d (h.2.2.1 _ (feasibleNull gs))

theorem riskBound {gs : Panel} {f : Rule} {s t : Rat} (h : controls gs f s t) :
    1 - loss gs ≤ overlap gs ∧ overlap gs ≤ s + t := by
  obtain ⟨_,b,c⟩ := productBound gs
  have := powerBound h
  have := Rat.mul_le_mul_of_nonneg_right b h.2.1
  exact ⟨c,by grind⟩

theorem gainBound {gs : Panel} {f : Rule} {s t : Rat} (h : controls gs f s t) :
    1 - t - s ≤ loss gs := by
  have := riskBound h
  grind

-- A finite version of the sequence in the paper on perfect fourth powers.
-- For every r ≥ 18 take m = r^4 and m^2 groups, each with threshold r.
theorem natGrowth (r : Nat) : r + 1 ≤ 2^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; omega

theorem exponent (r : Nat) (hr : 18 ≤ r) :
    (r^4)^2 * 2^r ≤ 2^(r^4 / block r) := by
  have hp : 0 < block r := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have step : 9*r ≤ r^4 / block r := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    have z := Nat.mul_le_mul_right (r^3) hr
    unfold block
    grind
  have l : (r^4)^2 ≤ ((2^r)^4)^2 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_of_succ_le (natGrowth r)) 4) 2
  have h := Nat.mul_le_mul_right (2^r) l
  rw [← Nat.pow_mul (2^r) 4 2, ← Nat.pow_mul 2 r (4*2), ← Nat.pow_add] at h
  apply Nat.le_trans h
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem cancel (j : Nat) : (↑((2:Nat)^j):Rat) * (1/2:Rat)^j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Rat.natCast_mul,Rat.pow_succ]
    grind

theorem lossCopies (g : Group) (k : Nat) :
    loss (List.replicate k g) = (k:Rat)*(1/2:Rat)^(g.n / block g.r) := by
  induction k with
  | zero => simp [loss]
  | succ k ih =>
    rw [List.replicate_succ,loss,ih]
    grind

def design (r : Nat) (hr : 18 ≤ r) : Group :=
  ⟨r^4,r,by omega,by
    have t := Nat.pow_le_pow_right (show 0 < r by omega) (show 1 ≤ 4 by decide)
    simpa using t⟩

def family (r : Nat) (hr : 18 ≤ r) : Panel :=
  List.replicate ((r^4)^2) (design r hr)

theorem familyLoss (r : Nat) (hr : 18 ≤ r) :
    loss (family r hr) ≤ (1/2:Rat)^r := by
  rw [family,lossCopies]
  change (↑((r^4)^2):Rat)*(1/2:Rat)^(r^4 / block r) ≤ _
  have l := Rat.natCast_le_natCast.mpr (exponent r hr)
  rw [Rat.natCast_mul] at l
  have h := Rat.mul_le_mul_of_nonneg_right l
    (Rat.pow_nonneg (n:=r^4 / block r) (show (0:Rat) ≤ 1/2 by grind))
  rw [cancel] at h
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Nat.pow_pos (show 0 < 2 by decide) (n:=r)))
  rw [cancel]
  grind

-- This quantity is the H of Appendix R at totals equal to the radii.
def info : Panel → Rat
  | [] => 0
  | g::gs =>
    let x := (g.r:Rat)*g.r / g.n
    x*x/(1+x) + info gs

theorem infoCopies (g : Group) (k : Nat) :
    info (List.replicate k g) =
      let x := (g.r:Rat)*g.r / g.n
      (k:Rat)*(x*x/(1+x)) := by
  induction k with
  | zero => simp [info]
  | succ k ih =>
    rw [List.replicate_succ,info,ih]
    grind

theorem infoLower (r : Nat) (hr : 18 ≤ r) :
    (↑(r^4):Rat)/2 ≤ info (family r hr) := by
  let m : Rat := ↑(r^4)
  let x := (r:Rat)*r/m
  have pos : 0 < m := Rat.natCast_pos.mpr (Nat.pow_pos (by omega))
  have eq : x*m = (r:Rat)*r := Rat.div_mul_cancel (by grind)
  have hi : (r:Rat)*r ≤ m := by
    have h := Rat.natCast_le_natCast.mpr
      (Nat.pow_le_pow_right (show 0 < r by omega) (show 2 ≤ 4 by decide))
    rw [Nat.pow_two,Rat.natCast_mul] at h
    exact h
  have lo : (0:Rat) ≤ (r:Rat)*r := Rat.mul_nonneg (by grind) (by grind)
  have bounds : 0 ≤ x ∧ x ≤ 1 := by
    constructor
    · apply Rat.le_of_mul_le_mul_left _ pos; grind
    · apply Rat.le_of_mul_le_mul_left _ pos; grind
  have cancelX : x*x/(1+x)*(1+x) = x*x := Rat.div_mul_cancel (by grind)
  have sq : (x*m)*(x*m) = m := by
    rw [eq]
    unfold m
    rw [Rat.natCast_pow]
    grind
  rw [family,infoCopies,Nat.pow_two (r^4),Rat.natCast_mul]
  change m/2 ≤ m*m*(x*x/(1+x))
  apply Rat.le_of_mul_le_mul_left _ (show 0 < 1+x by grind)
  have u := Rat.mul_le_mul_of_nonneg_left bounds.2 (show 0 ≤ m by grind)
  have v : (1+x)*(m*m*(x*x/(1+x))) = m := by
    calc
      _ = m*m*(x*x/(1+x)*(1+x)) := by grind
      _ = m := by rw [cancelX]; grind
  grind

theorem separation (r : Nat) (hr : 18 ≤ r) {f : Rule} {s t : Rat}
    (h : controls (family r hr) f s t) :
    (↑(r^4):Rat)/2 ≤ info (family r hr) ∧ 1-(1/2:Rat)^r ≤ s+t := by
  have := gainBound h
  have := familyLoss r hr
  exact ⟨infoLower r hr,by grind⟩


-- A minimum exists on the finite set of ternary witnesses. It suffices
-- to minimize there to exhibit a hard alternative for a given rule.
def words : Nat → List Gaps
  | 0 => [[]]
  | n+1 => [(-1:Int),0,1].flatMap (fun x => (words n).map (x::·))

theorem inWords {xs : Gaps} (h : legal xs) : xs ∈ words xs.length := by
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    rw [List.length_cons,words]
    have b := h x (by simp)
    apply List.mem_flatMap.mpr
    refine ⟨x,by simp; omega,List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    exact ih (fun y hy => h y (by simp [hy]))

theorem entries {gs : Panel} {xs : Gaps} (v : Witness gs xs) :
    legal xs ∧ xs.length = (fair gs).length := by
  induction v with
  | nil => simp [fair,legal]
  | cons a b _ _ ih =>
    exact ⟨joined a ih.1,by simp [fair,zeros,b,ih.2]⟩

theorem available (gs : Panel) : ∃ xs, Witness gs xs := by
  induction gs with
  | nil => exact ⟨[],.nil⟩
  | cons g gs ih =>
    obtain ⟨v,hv⟩ := ih
    have sum (n : Nat) : (List.replicate n (1:Int)).sum = (n:Int) := by
      induction n with
      | zero => rfl
      | succ n h => rw [List.replicate_succ,List.sum_cons,h]; omega
    have a : legal (List.replicate g.n 1) := by
      intro t ht
      have := List.eq_of_mem_replicate ht
      omega
    refine ⟨_,.cons a (by simp) ?_ hv⟩
    rw [sum]
    have := g.feasible
    unfold inside
    omega

theorem minimum (gs : Panel) (F : Gaps → Rat) :
    ∃ u, Witness gs u ∧ ∀ v, Witness gs v → F u ≤ F v := by
  classical
  let ws := (words (fair gs).length).filter (fun u => decide (Witness gs u))
  have member (v : Gaps) (hv : Witness gs v) : v ∈ ws := by
    obtain ⟨h,len⟩ := entries hv
    apply List.mem_filter.mpr
    exact ⟨by rw [← len]; exact inWords h,by simp [hv]⟩
  obtain ⟨x,hx⟩ := available gs
  have hx' : F x ∈ ws.map F := List.mem_map.mpr ⟨x,member x hx,rfl⟩
  have ne : ws.map F ≠ [] := by intro e; rw [e] at hx'; simp at hx'
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp (List.min_mem ne)
  have ok := (List.mem_filter.mp hu).2
  refine ⟨u,of_decide_eq_true ok,?_⟩
  intro v hv
  rw [eq]
  exact List.min_le_of_mem (List.mem_map.mpr ⟨v,member v hv,rfl⟩)

theorem hardAlternative (gs : Panel) (f : Rule) (hf : randomRule f) :
    ∃ w₀ w₁, zeroNull gs w₀ ∧ Net gs w₁ ∧
      overlap gs * reject w₁ f ≤ reject w₀ f ∧
      reject w₁ f - reject w₀ f ≤ 1 - overlap gs := by
  obtain ⟨u,hu,minimal⟩ := minimum gs (prob f)
  have a := domination gs (prob f) (prob f u) (rawMid f) (nonneg hf) minimal
  have b := (probBounds hf u (entries hu).1).2
  have c := Rat.mul_nonneg (show 0 ≤ 1-overlap gs by have := productBound gs; grind)
    (show 0 ≤ 1-prob f u by grind)
  refine ⟨_,_,feasibleNull gs,eligible hu,a,?_⟩
  change prob f u - prob f (fair gs) ≤ 1-overlap gs
  grind

theorem hardSequence (r : Nat) (hr : 18 ≤ r) (f : Rule) (hf : randomRule f) :
    let gs := family r hr
    (↑(r^4):Rat)/2 ≤ info gs ∧
      ∃ w₀ w₁, zeroNull gs w₀ ∧ Net gs w₁ ∧
        reject w₁ f - reject w₀ f ≤ (1/2:Rat)^r := by
  obtain ⟨u,v,hu,hv,_,e⟩ := hardAlternative (family r hr) f hf
  have := (productBound (family r hr)).2.2
  have := familyLoss r hr
  exact ⟨infoLower r hr,u,v,hu,hv,by grind⟩

#print axioms hardAlternative
#print axioms hardSequence
#print axioms geometric
#print axioms domination
#print axioms eligible
#print axioms powerBound
#print axioms riskBound
#print axioms gainBound
#print axioms separation

end Stopped
