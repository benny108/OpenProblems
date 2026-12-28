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
namespace Boundless.Curated.CS_J_FAIR_0024.Passive
namespace Few
variable {g k m n : Nat} {ε : Rat}

def key (i : Fin m) : Key g k m := fun _ => i
def law (i : Fin m) : Preference g k m := tilt (key i) (1/4) (by grind)

theorem marks (x : Doc g k m) :
    total (fun i => mark (key i) x) = 1 := by
  simpa only [mark,key,eq_comm] using pick x.2 (fun _ => 1)

theorem exchange {l : Nat} (f : Fin m → Fin l → Rat) :
    total (fun i => total (fun j => f i j)) = total (fun j => total (fun i => f i j)) :=
  swap f

theorem exchangeDocs (f : Fin m → Doc g k n → Rat) :
    total (fun i => docs (f i)) = docs (fun x => total (fun i => f i x)) := by
  unfold docs slots
  rw [exchange]
  congr 1
  funext r
  rw [exchange]
  congr 1
  funext j
  rw [exchange]

theorem divSum (f : Fin m → Rat) (d : Rat) :
    total (fun i => f i / d) = total f / d := by
  simp only [Rat.div_def, Rat.mul_comm _ d⁻¹,scale]

theorem budget (hg : 0 < g) (hk : 0 < k) (w : Attention g k) (R : Policy g k m) :
    total (fun i => exposure w R (mark (key i))) = 1 := by
  have h := exposureConst hg hk w R 1
  unfold exposure slots at *
  rw [divSum,exchange]
  refine Eq.trans ?_ h
  congr 2
  funext t
  rw [scale]
  congr 1
  rw [exchange]
  congr 1
  funext r
  rw [exchange]
  simp only [scale,marks]

theorem docMono (f u : Doc g k m → Rat) (h : ∀ x, f x ≤ u x) : docs f ≤ docs u := by
  apply mono
  intro r
  apply mono
  intro j
  exact mono _ _ fun i => h ((r,j),i)

def mean (f : Doc g k m → Doc g k m → Rat) :=
  (docs fun x => docs (f x)) / (size g k m:Rat)^2

theorem meanMono (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (f u : Doc g k m → Doc g k m → Rat) (h : ∀ x y, f x y ≤ u x y) :
    mean f ≤ mean u := by
  unfold mean
  rw [Rat.div_def,Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right
  · exact docMono _ _ fun x => docMono _ _ (h x)
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (Rat.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos hk hg) hm))))

theorem meanConst (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (b : Rat) :
    mean (g:=g) (k:=k) (m:=m) (fun _ _ => b) = b := by
  have pos := Rat.natCast_pos.mpr (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) hm)
  have z := Rat.mul_inv_cancel ((size g k m:Rat)^2)
    (by have := Rat.pow_pos (n:=2) pos; grind)
  have e (c : Rat) : docs (g:=g) (k:=k) (m:=m) (fun _ => c) = (size g k m:Rat)*c := by
    simp only [docs,slots,const,size,Rat.natCast_mul]; grind
  unfold mean
  rw [e,e,Rat.div_def,show (size g k m:Rat)*((size g k m:Rat)*b) =
      b*(size g k m:Rat)^2 by grind,Rat.mul_assoc,z,Rat.mul_one]

theorem meanSum (f : Fin n → Doc g k m → Doc g k m → Rat) :
    total (fun i => mean (f i)) = mean (fun x y => total (fun i => f i x y)) := by
  unfold mean
  rw [divSum,exchangeDocs]
  simp only [exchangeDocs]

def capture (w : Attention g k) (A : Learner g k m ε) (i : Fin m) (n : Nat) (s : Data g k m) :=
  observe (law i) (fun t => exposure w (A t).val (mark (key i))) n s

def nextVal (w : Attention g k) (A : Learner g k m ε) (i : Fin m) (n : Nat) (s : Data g k m)
    (x y : Doc g k m) :=
  (law i).win x y * capture w A i n ((x,y,true)::s) +
  (1-(law i).win x y) * capture w A i n ((x,y,false)::s)

theorem step (w : Attention g k) (A : Learner g k m ε) (i : Fin m) (n : Nat) (s : Data g k m) :
    capture w A i (n+1) s = mean (nextVal w A i n s) := by rfl

theorem bounded (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (w : Attention g k) (A : Learner g k m ε) (i : Fin m) (n : Nat) (s : Data g k m) :
    0 ≤ capture w A i n s ∧ capture w A i n s ≤ 1 := by
  induction n generalizing s with
  | zero =>
    have l := exposureMono hg hk w (A s).val (fun _ => 0) (mark (key i))
      (by intro x; unfold mark; split <;> grind)
    have u := exposureMono hg hk w (A s).val (mark (key i)) (fun _ => 1)
      (by intro x; unfold mark; split <;> grind)
    rw [exposureConst hg hk] at l u
    exact ⟨l,u⟩
  | succ n ih =>
    have e (x y : Doc g k m) : 0 ≤ nextVal w A i n s x y ∧ nextVal w A i n s x y ≤ 1 := by
      have := ih ((x,y,true)::s)
      have := ih ((x,y,false)::s)
      have := (law (g:=g) (k:=k) i).prob x y
      have c (p u v : Rat) (hp : 0 ≤ p ∧ p ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
          0 ≤ p*u + (1-p)*v ∧ p*u + (1-p)*v ≤ 1 := by
        have hq : 0 ≤ 1-p := by grind
        have := Rat.mul_le_mul_of_nonneg_left hu.1 hp.1
        have := Rat.mul_le_mul_of_nonneg_left hu.2 hp.1
        have := Rat.mul_le_mul_of_nonneg_left hv.1 hq
        have := Rat.mul_le_mul_of_nonneg_left hv.2 hq
        grind
      exact c _ _ _ this (ih _) (ih _)
    rw [step]
    have l := meanMono hg hk hm (fun _ _ => 0) _ (fun x y => (e x y).1)
    have u := meanMono hg hk hm _ (fun _ _ => 1) (fun x y => (e x y).2)
    rw [meanConst hg hk hm] at l
    rw [meanConst hg hk hm _] at u
    exact ⟨l,u⟩

theorem increment (a b u v : Rat) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    (1/2+1/4*(a-b))*u+(1-(1/2+1/4*(a-b)))*v ≤
    1/2*u+1/2*v+1/4*a+1/4*b := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> grind

theorem mass (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (w : Attention g k) (A : Learner g k m ε) (n : Nat) (s : Data g k m) :
    total (fun i => capture w A i n s) ≤ 1+(n:Rat)/2 := by
  induction n generalizing s with
  | zero =>
    simp only [capture,observe,budget hg hk]
    grind
  | succ n ih =>
    simp only [step w A _ n s]
    rw [meanSum (fun i => nextVal w A i n s)]
    refine Rat.le_trans (meanMono hg hk hm _ (fun _ _ => 1+((n+1:Nat):Rat)/2) ?_)
      (by rw [meanConst hg hk hm]; exact Rat.le_refl)
    intro x y
    let U := fun i => capture w A i n ((x,y,true)::s)
    let V := fun i => capture w A i n ((x,y,false)::s)
    have e (i : Fin m) : nextVal w A i n s x y ≤
        1/2*U i+1/2*V i+1/4*mark (key i) x+1/4*mark (key i) y := by
      apply increment
      · unfold mark; split <;> grind
      · unfold mark; split <;> grind
      · exact bounded hg hk hm w A i n _
      · exact bounded hg hk hm w A i n _
    refine Rat.le_trans (mono _ _ e) ?_
    have u : total U ≤ 1+(n:Rat)/2 := ih _
    have v : total V ≤ 1+(n:Rat)/2 := ih _
    simp only [add,scale,marks,Rat.natCast_add]
    grind

theorem low (f : Fin m → Rat) (hm : 0 < m) (h : total f ≤ (m:Rat)*(3/4)) :
    ∃ i, f i ≤ 3/4 := by
  cases m with
  | zero => omega
  | succ l =>
    apply Classical.byContradiction
    intro bad
    have e (i : Fin (l+1)) : 3/4 < f i := by
      have b : ¬ f i ≤ 3/4 := fun z => bad ⟨i,z⟩
      grind
    have u := mono (fun _ : Fin l => 3/4) (fun i => f i.succ) (fun i => Rat.le_of_lt (e _))
    rw [const] at u
    rw [split,Rat.natCast_add] at h
    have := e 0
    grind

theorem fewPairs (hg : 0 < g) (hk : 0 < k) (hm : 2 ≤ m) (hn : 2*n ≤ m)
    (he : 0 ≤ ε) (w : Attention g k) (A : Learner g k m ε) :
    ∃ p : Preference g k m, interior p ∧
      ∃ R : Policy g k m, fair 0 R ∧ fair ε R ∧
        (∀ Q : Policy g k m, value w p Q ≤ value w p R) ∧
        1/16 ≤ regret w p A n R := by
  have mp : 0 < m := by omega
  have b := mass hg hk mp w A n []
  have m2 := Rat.natCast_le_natCast.mpr hm
  have n2 := Rat.natCast_le_natCast.mpr hn
  rw [Rat.natCast_mul] at n2
  obtain ⟨i,hi⟩ := low (fun i => capture w A i n []) mp (by grind)
  refine ⟨law i,tiltInside _ _ _,oracle hg (key i),oracleFair hg _ _ (by grind),
      oracleFair hg _ _ he,oracleOptimal hg hk mp _ _ _ _,?_⟩
  unfold capture law at hi
  unfold law
  rw [regretIdentity hg hk mp]
  grind
#print axioms fewPairs

theorem scoreRange (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (x : Doc g k m) :
    0 ≤ borda p x ∧ borda p x ≤ 1 := by
  have e (c : Rat) : docs (g:=g) (k:=k) (m:=m) (fun _ => c) = (size g k m:Rat)*c := by
    simp only [docs,slots,const,size,Rat.natCast_mul]; grind
  have pos := Rat.natCast_pos.mpr (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) hm)
  have z := Rat.mul_inv_cancel (size g k m:Rat) (by grind)
  have l := docMono (fun _ => 0) (p.win x) (fun y => (p.prob x y).1)
  have u := docMono (p.win x) (fun _ => 1) (fun y => (p.prob x y).2)
  rw [e,Rat.mul_zero] at l
  rw [e,Rat.mul_one] at u
  have t := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  rw [borda,Rat.div_def]
  exact ⟨Rat.mul_nonneg l t,Rat.le_trans (Rat.mul_le_mul_of_nonneg_right u t) (by rw [z]; exact Rat.le_refl)⟩

theorem valueRange (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (w : Attention g k) (R : Policy g k m) :
    0 ≤ value w p R ∧ value w p R ≤ 1 := by
  have l := exposureMono hg hk w R (fun _ => 0) (borda p) (fun x => (scoreRange hg hk hm p x).1)
  have u := exposureMono hg hk w R (borda p) (fun _ => 1) (fun x => (scoreRange hg hk hm p x).2)
  rw [exposureConst hg hk] at l u
  exact ⟨l,u⟩

theorem saturated (hg : 0 < g) (hk : 0 < k) (hm : 2 ≤ m) (hn : 0 < n) (hs : n ≤ m) :
    rate g k m n = 1 := by
  have lg : 0 < m.log2 := by
    have t := Nat.log2_lt (n:=m) (k:=1) (by omega)
    omega
  have h : n ≤ size g k m * m.log2 :=
    Nat.le_trans hs (Nat.le_trans (Nat.le_mul_of_pos_left m (Nat.mul_pos hk hg))
      (Nat.le_mul_of_pos_right _ lg))
  have pos := Rat.natCast_pos.mpr hn
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rw [Rat.mul_inv_cancel _ (by grind)] at u
  unfold rate
  rw [Rat.div_def]
  grind

theorem smallSample (g k m n : Nat) (hg : 2 ≤ g) (hk : 1 ≤ k) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hs : 2*n ≤ m) (ε : Rat) (he : 0 ≤ ε) (w : Attention g k) :
    (∃ A : Learner g k m ε, ∀ p : Preference g k m, ∀ R : Policy g k m, fair ε R →
      (max (regret w p A n R) 0)^2 ≤ 1 * rate g k m n) ∧
    (∀ A : Learner g k m ε, ∃ p : Preference g k m, interior p ∧
      ∃ R : Policy g k m, fair 0 R ∧ fair ε R ∧
        (∀ Q : Policy g k m, value w p Q ≤ value w p R) ∧
        0 ≤ regret w p A n R ∧ 1/256 * rate g k m n ≤ (regret w p A n R)^2) := by
  have gp : 0 < g := by omega
  have mp : 0 < m := by omega
  rw [saturated gp hk hm hn (by omega)]
  constructor
  · let a : Key g k m := key ⟨0,mp⟩
    let Q := oracle gp a
    refine ⟨fun _ => ⟨Q,oracleFair gp a ε he⟩,?_⟩
    intro p R _
    have e : observe p (fun _ => value w p Q) n [] = value w p Q := by
      simpa only [Rat.zero_mul,Rat.add_zero] using
        observeAffine gp hk mp p n [] (fun _ => 1) (value w p Q) 0
    change (max (value w p R - observe p (fun _ => value w p Q) n []) 0)^2 ≤ _
    rw [e]
    have h : (max (value w p R - value w p Q) 0) ≤ 1 := by
      have := valueRange gp hk mp p w R
      have := valueRange gp hk mp p w Q
      grind
    have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ max (value w p R - value w p Q) 0 by grind)
    grind
  · intro A
    obtain ⟨p,hp,R,h0,hε,hQ,hr⟩ := fewPairs gp hk hm hs he w A
    refine ⟨p,hp,R,h0,hε,hQ,by grind,?_⟩
    have := Rat.mul_le_mul_of_nonneg_right hr (show 0 ≤ regret w p A n R by grind)
    grind
#print axioms smallSample
end Few
end Boundless.Curated.CS_J_FAIR_0024.Passive
