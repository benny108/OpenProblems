import Init

/-! CS-J-FAIR-0024, Fair OP-A2. Passive pairwise document ranking.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_J_FAIR_0024

def total {n : Nat} (f : Fin n → Rat) := ((List.finRange n).map f).sum

-- There are K = k*g displayed ranks and N = K*m documents.
-- Slot (r,j) denotes rank r*g+j. Only a document's group is protected.
abbrev Slot (g k : Nat) := Fin k × Fin g
abbrev Doc (g k m : Nat) := Slot g k × Fin m
variable {g k m : Nat}

def slots (f : Slot g k → Rat) := total fun r => total fun j => f (r,j)
def docs (f : Doc g k m → Rat) := slots fun b => total fun i => f (b,i)
def size (g k m : Nat) := k*g*m

structure Attention (g k : Nat) where
  weight : Slot g k → Rat
  spread : ∀ r, 1/2 ≤ weight r ∧ weight r ≤ 2
  normalized : slots weight = ((k*g:Nat):Rat)

-- The sample, including both identities and the preferred side, is public
-- to the learner. No choice of query is delegated to it.
structure Preference (g k m : Nat) where
  win : Doc g k m → Doc g k m → Rat
  prob : ∀ x y, 0 ≤ win x y ∧ win x y ≤ 1
  reciprocal : ∀ x y, win x y + win y x = 1

def borda (p : Preference g k m) (x : Doc g k m) :=
  docs (fun y => p.win x y) / size g k m

abbrev Data (g k m : Nat) := List (Doc g k m × Doc g k m × Bool)

def observe (p : Preference g k m) (f : Data g k m → Rat) : Nat → Data g k m → Rat
  | 0,s => f s
  | n+1,s =>
    (docs fun x => docs fun y =>
      p.win x y * observe p f n ((x,y,true)::s) +
      (1-p.win x y) * observe p f n ((x,y,false)::s)) / (size g k m:Rat)^2

-- The policy is an actual distribution on ordered lists without replacement.
structure Policy (g k m : Nat) where
  seeds : Nat
  prob : Fin seeds → Rat
  nonneg : ∀ t, 0 ≤ prob t
  normalized : total prob = 1
  rank : Fin seeds → Slot g k → Doc g k m
  distinct : ∀ t i j, rank t i = rank t j → i = j

def share (R : Policy g k m) (i : Slot g k) (a : Fin g) :=
  total fun t => if (R.rank t i).1.2 = a then R.prob t else 0

def fair (ε : Rat) (R : Policy g k m) :=
  ∀ i a, 1-ε ≤ (g:Rat)*share R i a ∧ (g:Rat)*share R i a ≤ 1+ε

def value (w : Attention g k) (p : Preference g k m) (R : Policy g k m) :=
  (total fun t => R.prob t * slots (fun i => w.weight i * borda p (R.rank t i))) / (k*g:Nat)

abbrev Learner (g k m : Nat) (ε : Rat) :=
  Data g k m → {R : Policy g k m // fair ε R}

def regret (w : Attention g k) (p : Preference g k m) {ε : Rat}
    (A : Learner g k m ε) (n : Nat) (R : Policy g k m) :=
  value w p R - observe p (fun s => value w p (A s).val) n []

-- Square the expected value gap, with saturation for small samples.
def rate (g k m n : Nat) : Rat :=
  min 1 (((size g k m * m.log2 : Nat):Rat) / n)

def interior (p : Preference g k m) :=
  ∀ x y, 1/4 ≤ p.win x y ∧ p.win x y ≤ 3/4

def OpenProblem : Prop :=
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
    ∀ (g k m n : Nat), 2 ≤ g → 1 ≤ k → 2 ≤ m → 1 ≤ n →
    ∀ (ε : Rat), 0 ≤ ε → ∀ w : Attention g k,
    (∃ A : Learner g k m ε, ∀ p : Preference g k m, ∀ R : Policy g k m, fair ε R →
      (max (regret w p A n R) 0)^2 ≤ C * rate g k m n) ∧
    (∀ A : Learner g k m ε, ∃ p : Preference g k m, interior p ∧
      ∃ R : Policy g k m, fair 0 R ∧ fair ε R ∧
        (∀ Q : Policy g k m, value w p Q ≤ value w p R) ∧
        0 ≤ regret w p A n R ∧ c * rate g k m n ≤ (regret w p A n R)^2)

end Boundless.Curated.CS_J_FAIR_0024

namespace Boundless.Curated.CS_J_FAIR_0024
namespace Passive
variable {g k m n : Nat}
theorem split (f : Fin (m+1) → Rat) :
    total f = f 0 + total (fun i : Fin m => f i.succ) := by
  simp [total,List.finRange_succ,Function.comp_def]

theorem add (f g : Fin m → Rat) :
    total (fun i => f i + g i) = total f + total g := by
  induction m with
  | zero => simp [total]; grind
  | succ m ih =>
    rw [split,split f,split g,ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem scale (c : Rat) (f : Fin m → Rat) :
    total (fun i => c*f i) = c*total f := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [split,split f,ih (fun i => f i.succ)]; grind

theorem const (m : Nat) (c : Rat) : total (fun _ : Fin m => c) = m*c := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [split,ih,Rat.natCast_add]; grind

theorem mono (f g : Fin m → Rat) (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [split,split g]
    have := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    have := h 0
    grind

theorem swap (f : Fin m → Fin k → Rat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction m with
  | zero =>
    have e (g : Fin 0 → Rat) : total g = 0 := by simp [total]
    simp only [e,const,Rat.mul_zero]
  | succ m ih =>
    simp only [split (m:=m)]
    rw [add,ih (fun i => f i.succ)]

theorem pick (j : Fin m) (f : Fin m → Rat) :
    total (fun i => if i = j then f i else 0) = f j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [split]
    cases j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero,const,Rat.add_zero]
    | succ j =>
      simpa [show (0:Fin (m+1)) ≠ j.succ from (Fin.succ_ne_zero j).symm,Rat.zero_add]
        using ih j (fun i => f i.succ)


def spin (a b : Fin g) : Fin g :=
  ⟨if a.val+b.val < g then a.val+b.val else a.val+b.val-g,by split <;> omega⟩

theorem spinCancel (x y z : Fin g) (e : spin x z = spin y z) : x = y := by
  have h := congrArg Fin.val e
  simp only [spin] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

theorem uniqueSeed (x a : Fin g) :
    ∃ t : Fin g, ∀ j : Fin g, spin x j = a ↔ j = t := by
  let t : Fin g := ⟨if x.val ≤ a.val then a.val-x.val else g-x.val+a.val,by split <;> omega⟩
  refine ⟨t,?_⟩
  intro j
  rw [Fin.ext_iff,Fin.ext_iff (a:=j)]
  simp only [spin,t]
  split <;> split <;> omega

abbrev Key (g k m : Nat) := Slot g k → Fin m
def shift (t : Fin g) (i : Slot g k) : Slot g k := (i.1,spin i.2 t)

def oracle (hg : 0 < g) (a : Key g k m) : Policy g k m where
  seeds := g
  prob := fun _ => (g:Rat)⁻¹
  nonneg := fun _ => Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hg))
  normalized := by
    rw [const]; exact Rat.mul_inv_cancel _ (by have := Rat.natCast_pos.mpr hg; grind)
  rank := fun t i => (shift t i, a (shift t i))
  distinct := by
    intro t i j h
    have q := congrArg Prod.fst h
    have u : (shift t i).1 = (shift t j).1 := congrArg Prod.fst q
    have v : (shift t i).2 = (shift t j).2 := congrArg Prod.snd q
    exact Prod.ext u (spinCancel i.2 j.2 t v)

theorem oracleFair (hg : 0 < g) (a : Key g k m) (ε : Rat) (he : 0 ≤ ε) :
    fair ε (oracle hg a) := by
  intro i j
  obtain ⟨t,h⟩ := uniqueSeed i.2 j
  have z : share (oracle hg a) i j = (g:Rat)⁻¹ := by
    change total (fun r => if spin i.2 r = j then (g:Rat)⁻¹ else 0) = _
    simp only [h]
    exact pick t (fun _ => (g:Rat)⁻¹)
  rw [z,Rat.mul_inv_cancel _ (by have := Rat.natCast_pos.mpr hg; grind)]
  grind

def mark (a : Key g k m) (x : Doc g k m) : Rat :=
  if x.2 = a x.1 then 1 else 0

def tilt (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) : Preference g k m where
  win := fun x y => 1/2+δ*(mark a x-mark a y)
  prob := by intro x y; unfold mark; split <;> split <;> grind
  reciprocal := by intro x y; grind

theorem tiltInside (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) :
    interior (tilt a δ h) := by
  intro x y
  simp only [tilt,mark]
  split <;> split <;> grind

theorem docAffine (b c : Rat) (f : Doc g k m → Rat) :
    docs (fun x => b+c*f x) = (size g k m:Rat)*b + c*docs f := by
  simp only [docs,slots,add,scale,const,size,Rat.natCast_mul]
  grind

theorem sumMark (a : Key g k m) : docs (mark a) = ((k*g:Nat):Rat) := by
  have z (b : Slot g k) : total (fun i => mark a (b,i)) = 1 := pick (a b) (fun _ => 1)
  simp only [docs,slots,z,const,Rat.natCast_mul]
  grind

def base (δ : Rat) (m : Nat) := 1/2 - δ/(m:Rat)

theorem tiltBorda (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) (x : Doc g k m) :
    borda (tilt a δ h) x = base δ m + δ*mark a x := by
  have e : (fun y => (tilt a δ h).win x y) =
      fun y => (1/2+δ*mark a x)+(-δ)*mark a y := by funext y; simp only [tilt]; grind
  have z : 0 < (size g k m:Rat) := Rat.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos hk hg) hm)
  have y := Rat.mul_inv_cancel (size g k m:Rat) (by grind)
  have t := Rat.mul_inv_cancel (m:Rat) (by have := Rat.natCast_pos.mpr hm; grind)
  rw [borda,e,docAffine,sumMark,Rat.div_def]
  have v : (size g k m:Rat) * (m:Rat)⁻¹ = ((k*g:Nat):Rat) := by
    unfold size
    rw [Rat.natCast_mul,Rat.mul_assoc,t,Rat.mul_one]
  rw [← v]
  have a1 (d e b r s : Rat) (z : d*s = 1) :
      (d*e+b*(d*r))*s = e+b*r := by
    rw [show d*e+b*(d*r) = (e+b*r)*d by grind,Rat.mul_assoc,z,Rat.mul_one]
  rw [a1 _ _ _ _ _ y,base,Rat.div_def]; grind
#print axioms tiltBorda

def exposure (w : Attention g k) (R : Policy g k m) (f : Doc g k m → Rat) :=
  (total fun t => R.prob t * slots (fun i => w.weight i * f (R.rank t i))) / (k*g:Nat)

theorem exposureMono (hg : 0 < g) (hk : 0 < k) (w : Attention g k) (R : Policy g k m)
    (f u : Doc g k m → Rat) (h : ∀ x, f x ≤ u x) :
    exposure w R f ≤ exposure w R u := by
  have y := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos hk hg))
  unfold exposure slots
  rw [Rat.div_def,Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt y)
  apply mono
  intro t
  apply Rat.mul_le_mul_of_nonneg_left _ (R.nonneg t)
  apply mono
  intro r
  apply mono
  intro j
  exact Rat.mul_le_mul_of_nonneg_left (h _) (by have := w.spread (r,j); grind)

theorem exposureAffine (hg : 0 < g) (hk : 0 < k) (w : Attention g k) (R : Policy g k m)
    (b c : Rat) (f : Doc g k m → Rat) :
    exposure w R (fun x => b+c*f x) = b+c*exposure w R f := by
  have e (t : Fin R.seeds) :
      R.prob t * slots (fun i => w.weight i * (b+c*f (R.rank t i))) =
      (b*((k*g:Nat):Rat))*R.prob t + c*(R.prob t * slots (fun i => w.weight i * f (R.rank t i))) := by
    have z (i : Slot g k) : w.weight i * (b+c*f (R.rank t i)) =
        b*w.weight i + c*(w.weight i*f (R.rank t i)) := by grind
    have h := w.normalized
    simp only [z,slots,add,scale] at h ⊢
    rw [h]; grind
  have y := Rat.mul_inv_cancel ((k*g:Nat):Rat)
    (by have := Rat.natCast_pos.mpr (Nat.mul_pos hk hg); grind)
  unfold exposure
  simp only [e,add,scale,R.normalized,Rat.mul_one]
  rw [Rat.div_def,Rat.div_def,Rat.add_mul,Rat.mul_assoc b,y,Rat.mul_one,Rat.mul_assoc]

theorem exposureConst (hg : 0 < g) (hk : 0 < k) (w : Attention g k) (R : Policy g k m)
    (b : Rat) : exposure w R (fun _ => b) = b := by
  simpa only [Rat.zero_mul,Rat.add_zero] using exposureAffine hg hk w R b 0 (fun _ => 1)

theorem tiltValue (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (w : Attention g k)
    (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) (R : Policy g k m) :
    value w (tilt a δ h) R = base δ m + δ*exposure w R (mark a) := by
  change exposure w R (borda (tilt a δ h)) = _
  rw [funext (tiltBorda hg hk hm a δ h),exposureAffine hg hk]

theorem oracleMark (hg : 0 < g) (hk : 0 < k) (w : Attention g k) (a : Key g k m) :
    exposure w (oracle hg a) (mark a) = 1 := by
  have e (t : Fin (oracle hg a).seeds) (i : Slot g k) :
      mark a ((oracle hg a).rank t i) = 1 := by simp [oracle,mark]
  have u := exposureConst hg hk w (oracle hg a) 1
  unfold exposure at *
  simp only [e]
  exact u

theorem oracleOptimal (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (w : Attention g k)
    (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) (Q : Policy g k m) :
    value w (tilt a δ h) Q ≤ value w (tilt a δ h) (oracle hg a) := by
  have v := exposureMono hg hk w Q (mark a) (fun _ => 1)
    (by intro x; unfold mark; split <;> grind)
  rw [exposureConst hg hk] at v
  rw [tiltValue hg hk hm,tiltValue hg hk hm,oracleMark hg hk]
  have := Rat.mul_le_mul_of_nonneg_left v h.1
  grind
#print axioms oracleFair
#print axioms oracleOptimal

theorem docsScale (c : Rat) (f : Doc g k m → Rat) :
    docs (fun i => c*f i) = c*docs f := by simp only [docs,slots,scale]

theorem observeAffine (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (n : Nat) (s : Data g k m) (f : Data g k m → Rat) (b c : Rat) :
    observe p (fun t => b+c*f t) n s = b+c*observe p f n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let F := fun x y => p.win x y * observe p f n ((x,y,true)::s) +
      (1-p.win x y)*observe p f n ((x,y,false)::s)
    have e (x y : Doc g k m) :
        p.win x y * observe p (fun t => b+c*f t) n ((x,y,true)::s) +
        (1-p.win x y) * observe p (fun t => b+c*f t) n ((x,y,false)::s) =
        b+c*F x y := by rw [ih,ih]; unfold F; grind
    have pos := Rat.natCast_pos.mpr (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) hm)
    have z := Rat.mul_inv_cancel ((size g k m:Rat)^2)
      (by have := Rat.pow_pos (n:=2) pos; grind)
    have eq (x : Doc g k m) : docs (fun y => b+c*F x y) =
        (size g k m:Rat)*b + c*docs (F x) := docAffine _ _ _
    rw [observe,observe]
    simp only [e,eq]
    rw [docAffine _ _ (fun x => docs (F x)),Rat.div_def,Rat.div_def]
    rw [show (size g k m:Rat)*((size g k m:Rat)*b) = b*(size g k m:Rat)^2 by grind,
      Rat.add_mul,Rat.mul_assoc b,z,Rat.mul_one,Rat.mul_assoc]

theorem regretIdentity (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (w : Attention g k)
    (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) {ε : Rat}
    (A : Learner g k m ε) (n : Nat) :
    regret w (tilt a δ h) A n (oracle hg a) =
      δ*(1-observe (tilt a δ h) (fun s => exposure w (A s).val (mark a)) n []) := by
  unfold regret
  simp only [tiltValue hg hk hm,oracleMark hg hk]
  rw [observeAffine hg hk hm _ _ _ (fun s => exposure w (A s).val (mark a))]
  grind
#print axioms regretIdentity
end Passive
end Boundless.Curated.CS_J_FAIR_0024
