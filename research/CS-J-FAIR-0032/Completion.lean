import Init

/-! CS-J-FAIR-0032. Group-blind deployment of a finite menu of
autoregressive language models under survey nonresponse and population shift.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_J_FAIR_0032

abbrev Text := List Bool
abbrev Decoder := Text → Text → Rat

-- Fixed-length binary token generation. Prefix probabilities may depend
-- on the entire prompt and generated history, never on the audit group.
def expectation (d : Decoder) (x : Text) (score : Text → Rat) :
    Nat → Text → Rat
  | 0,h => score h
  | t+1,h =>
    let p := d x h
    (1-p)*expectation d x score t (h ++ [false]) +
      p*expectation d x score t (h ++ [true])

def total {n : Nat} (f : Fin n → Rat) := ((List.finRange n).map f).sum
def law {n : Nat} (w : Fin n → Rat) := (∀ i, 0 ≤ w i) ∧ total w = 1

structure Library (m k : Nat) where
  model : Fin m → Decoder
  prob : ∀ i x h, 0 ≤ model i x h ∧ model i x h ≤ 1
  grade : Text → Text → Fin (k+1)
  depth : Nat

structure Record (k : Nat) where
  prompt : Text
  observed : List (Fin (k+1))
  missing : Nat
  population : 0 < observed.length + missing

variable {m g k q : Nat}

def response (p : Library m k) (i : Fin m) (x : Text) (r : Fin k) :=
  expectation (p.model i) x
    (fun h => if (p.grade x h).val ≤ r.val then 1 else 0) p.depth []

def output (p : Library m k) (w : Fin m → Rat) (x : Text) (r : Fin k) :=
  total fun i => w i * response p i x r

-- Normalized ordinal Wasserstein distance for one completion.
def distance (p : Library m k) (w : Fin m → Rat) (b : Record k)
    (u : List (Fin (k+1))) :=
  let ys := b.observed ++ u
  (total fun r =>
    let t := ((ys.filter fun y => decide (y.val ≤ r.val)).length : Rat) / ys.length
    let e := output p w b.prompt r - t
    max e (-e)) / k

def peak (xs : List Rat) := xs.foldl max 0

def loss (p : Library m k) (w : Fin m → Rat) (b : Record k) :=
  peak ((List.finRange (k+1)).map fun j => distance p w b (List.replicate b.missing j))

-- Only the sampled records and their group labels are seen by the learner.
structure World (g k q : Nat) where
  record : Fin g → Fin q → Record k
  source : Fin g → Fin q → Rat
  future : Fin g → Fin q → Rat
  srcLaw : ∀ a, law (source a)
  dstLaw : ∀ a, law (future a)

def shift (z : World g k q) (δ : Rat) :=
  ∀ a, (total fun i =>
    let e := z.source a i - z.future a i
    max e (-e)) ≤ 2*δ

def risk (p : Library m k) (z : World g k q) (w : Fin m → Rat) :=
  peak ((List.finRange g).map fun a =>
    total fun i => z.future a i * loss p w (z.record a i))

abbrev Data (g k : Nat) := List (Fin g × Record k)
abbrev Router (m : Nat) := {w : Fin m → Rat // law w}
abbrev Learner (m g k : Nat) := Data g k → Router m

def draw (z : World g k q) (f : Data g k → Rat) : List (Fin g) → Data g k → Rat
  | [],s => f s
  | a::as,s => total fun i => z.source a i * draw z f as ((a,z.record a i)::s)

def testRisk (n : Nat) (p : Library m k) (z : World g k q) (A : Learner m g k) :=
  draw z (fun s => risk p z (A s).val)
    ((List.finRange g).flatMap fun a => List.replicate n a) []

-- Squared expected excess, with the square outside the sampling expectation.
def rate (n m g : Nat) (δ : Rat) : Rat :=
  min 1 (δ^2 + ((Nat.log2 m + Nat.log2 g : Nat) : Rat) / n)

-- A genuinely stochastic three-token subclass. The second token depends
-- on the first. A third token can send either outcome to the middle grade.
def rubric (h : Text) : Fin 3 :=
  match h with
  | [a,b,c] => if c then 1 else if a = b then 2 else 0
  | _ => 1

def restricted (p : Library m 2) :=
  p.depth = 3 ∧ (∀ x h, p.grade x h = rubric h) ∧
  (∀ i x h, 1/4 ≤ p.model i x h ∧ p.model i x h ≤ 3/4) ∧
  ∀ i x, p.model i x [true] ≠ p.model i x [false]

/-- Robust completion, distribution-free learning and a matching worst-case
lower bound for group-blind shared routing. -/
def OpenProblem : Prop :=
  (∀ m k : Nat, 0 < m → 0 < k → ∀ (p : Library m k) (w : Router m)
    (b : Record k) (u : List (Fin (k+1))), u.length = b.missing →
    distance p w.val b u ≤ loss p w.val b) ∧
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
    ∀ (n m g : Nat) (δ : Rat), 0 < n → 2 ≤ m → 2 ≤ g → 0 ≤ δ → δ ≤ 1 →
      (∀ k : Nat, 0 < k → ∀ p : Library m k, ∃ A : Learner m g k,
        ∀ q : Nat, ∀ z : World g k q, shift z δ → ∀ w : Router m,
          let e := testRisk n p z A - risk p z w.val
          (max e 0)^2 ≤ C * rate n m g δ) ∧
      (∃ p : Library m 2, restricted p ∧ ∀ A : Learner m g 2,
        ∃ q : Nat, ∃ z : World g 2 q, shift z δ ∧
          (∀ a i, (z.record a i).missing = 0) ∧
          ∃ w : Router m,
            let e := testRisk n p z A - risk p z w.val
            0 ≤ e ∧ c * rate n m g δ ≤ e^2) ∧
      -- Isolate the group penalty without prompt shift or menu growth.
      (∃ p : Library 2 2, restricted p ∧ ∀ A : Learner 2 g 2,
        ∃ z : World g 2 2, z.source = z.future ∧
          (∀ a i, (z.record a i).prompt = [] ∧
            (z.record a i).missing = 0 ∧
            (z.record a i).observed = [if i.val = 0 then 0 else 2]) ∧
          ∃ w : Router 2,
            let e := testRisk n p z A - risk p z w.val
            0 ≤ e ∧ c * rate n 2 g 0 ≤ e^2)

end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032

def pairModel (i : Fin 2) (_ : Text) : Text → Rat
  | [b] => if b = (i.val == 1) then 3/4 else 1/4
  | _ => 1/2

def pairMenu : Library 2 2 where
  model := pairModel
  prob := by
    intro i x h
    cases h with
    | nil => simp only [pairModel]; decide +kernel
    | cons b h =>
      cases h with
      | nil => simp only [pairModel]; split <;> decide +kernel
      | cons => simp only [pairModel]; decide +kernel
  grade := fun _ => rubric
  depth := 3

theorem genuine : restricted pairMenu := by
  refine ⟨rfl,fun _ _ => rfl,?_,?_⟩
  · intro i x h
    cases h with
    | nil => simp only [pairMenu,pairModel]; decide +kernel
    | cons b h =>
      cases h with
      | nil => simp only [pairMenu,pairModel]; split <;> decide +kernel
      | cons => simp only [pairMenu,pairModel]; decide +kernel
  · intro i x
    simp only [pairMenu,pairModel]
    cases (i.val == 1) <;> decide +kernel

theorem pairCuts :
    response pairMenu 0 [] 0 = 3/8 ∧ response pairMenu 0 [] 1 = 7/8 ∧
    response pairMenu 1 [] 0 = 1/8 ∧ response pairMenu 1 [] 1 = 5/8 := by
  decide +kernel
end Boundless.Curated.CS_J_FAIR_0032
#print axioms Boundless.Curated.CS_J_FAIR_0032.genuine
#print axioms Boundless.Curated.CS_J_FAIR_0032.pairCuts

namespace Boundless.Curated.CS_J_FAIR_0032
variable {m g k q : Nat}
def sumOn {α : Type} (xs : List α) (f : α → Rat) := (xs.map f).sum

section
variable {α β : Type}
theorem addOn (xs : List α) (f g : α → Rat) :
    sumOn xs (fun a => f a + g a) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => simp [sumOn]; grind
  | cons a xs ih =>
    unfold sumOn at *
    simp only [List.map_cons,List.sum_cons,ih]
    grind
theorem scaleOn (xs : List α) (c : Rat) (f : α → Rat) :
    sumOn xs (fun a => c*f a) = c*sumOn xs f := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    unfold sumOn at *
    simp only [List.map_cons,List.sum_cons,ih]
    grind
theorem constOn (xs : List α) (c : Rat) :
    sumOn xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    unfold sumOn at *
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Rat.natCast_add]
    grind
theorem leOn (xs : List α) (f g : α → Rat) (h : ∀ i, f i ≤ g i) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    unfold sumOn at *
    simp only [List.map_cons,List.sum_cons]
    have := h a
    grind
theorem swapOn (xs : List α) (ys : List β) (f : α → β → Rat) :
    sumOn xs (fun i => sumOn ys (f i)) = sumOn ys (fun j => sumOn xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    have z (g : α → Rat) : sumOn [] g = 0 := rfl
    simp only [z,constOn,Rat.mul_zero]
  | cons a xs ih =>
    have h (g : α → Rat) : sumOn (a::xs) g = g a + sumOn xs g := by simp [sumOn]
    simp only [h,addOn,ih]
theorem absOn (xs : List α) (f : α → Rat) :
    max (sumOn xs f) (-sumOn xs f) ≤ sumOn xs (fun a => max (f a) (-f a)) := by
  have h := leOn xs f (fun a => max (f a) (-f a)) (by intro; grind)
  have b := leOn xs (fun a => (-1)*f a) (fun a => max (f a) (-f a)) (by intro; grind)
  rw [scaleOn] at b
  grind
theorem countOn (xs : List α) (p : α → Bool) (c : Rat) :
    sumOn xs (fun a => if p a then c else 0) = (xs.filter p).length*c := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    unfold sumOn at *
    cases e : p a <;> simp [e,ih,Rat.natCast_add] <;> grind
end

theorem foldBound (xs : List Rat) (c : Rat) :
    c ≤ xs.foldl max c ∧ ∀ y ∈ xs, y ≤ xs.foldl max c := by
  induction xs generalizing c with
  | nil => simp
  | cons a xs ih =>
    have h := ih (max c a)
    rw [List.foldl_cons]
    constructor
    · grind
    intro y hy
    rcases List.mem_cons.mp hy with e | e
    · grind
    exact h.2 y e

theorem constantBound (p : Library m k) (w : Fin m → Rat) (b : Record k) (j : Fin (k+1)) :
    distance p w b (List.replicate b.missing j) ≤ loss p w b := by
  apply (foldBound _ 0).2
  exact List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩

variable (p : Library m k) (w : Fin m → Rat) (b : Record k)

def deviation (u : List (Fin (k+1))) (r : Fin k) : Rat :=
  let ys := b.observed ++ u
  output p w b.prompt r -
    ((ys.filter fun y => decide (y.val ≤ r.val)).length : Rat) / ys.length

theorem barycenter (u : List (Fin (k+1))) (h : u.length = b.missing) (r : Fin k) :
    sumOn u (fun j => deviation p w b (List.replicate b.missing j) r) =
    b.missing * deviation p w b u r := by
  let test := fun y : Fin (k+1) => decide (y.val ≤ r.val)
  let a := ((b.observed.filter test).length : Rat)
  let inv := ((b.observed.length + b.missing : Nat) : Rat)⁻¹
  let base := output p w b.prompt r - a*inv
  have atom (j : Fin (k+1)) :
      deviation p w b (List.replicate b.missing j) r =
        base + (if test j then -(b.missing:Rat)*inv else 0) := by
    unfold deviation base a inv test
    simp only [List.filter_append,List.filter_replicate,List.length_append,List.length_replicate,
      Rat.div_def]
    split <;> simp only [List.length_replicate,List.length_nil,Rat.natCast_add] <;> grind
  simp only [atom,addOn,constOn,countOn,h]
  unfold deviation base a inv test
  simp only [List.filter_append,List.length_append,h,Rat.div_def,Rat.natCast_add]
  grind

def magnitude (u : List (Fin (k+1))) (r : Fin k) :=
  max (deviation p w b u r) (-deviation p w b u r)

theorem magLe (u : List (Fin (k+1))) (h : u.length = b.missing) (r : Fin k) :
    b.missing*magnitude p w b u r ≤
    sumOn u (fun j => magnitude p w b (List.replicate b.missing j) r) := by
  have a := absOn u (fun j => deviation p w b (List.replicate b.missing j) r)
  rw [barycenter p w b u h r] at a
  unfold magnitude
  have z : (0:Rat) ≤ b.missing := by grind
  grind

theorem distanceSum (u : List (Fin (k+1))) :
    distance p w b u = (k:Rat)⁻¹ * sumOn (List.finRange k) (magnitude p w b u) := by
  unfold distance
  dsimp only
  rw [Rat.div_def,Rat.mul_comm]
  rfl

theorem mixtureBound (hk : 0 < k) (u : List (Fin (k+1))) (h : u.length = b.missing) :
    b.missing*distance p w b u ≤
      sumOn u (fun j => distance p w b (List.replicate b.missing j)) := by
  have v := leOn (List.finRange k) _ _ (magLe p w b u h)
  rw [scaleOn,← swapOn u (List.finRange k)
    (fun j => magnitude p w b (List.replicate b.missing j))] at v
  have pos := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hk)
  have a := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ (k:Rat)⁻¹ by grind)
  simp only [distanceSum,scaleOn]
  grind

theorem completionBound (hk : 0 < k) (u : List (Fin (k+1))) (h : u.length = b.missing) :
    distance p w b u ≤ loss p w b := by
  by_cases z : b.missing = 0
  · have u0 : u = [] := List.eq_nil_of_length_eq_zero (h.trans z)
    have a := constantBound p w b 0
    simpa [z,u0] using a
  have a := leOn u _ (fun _ => loss p w b) (constantBound p w b)
  rw [constOn,h] at a
  have c := Rat.le_trans (mixtureBound p w b hk u h) a
  by_cases e : distance p w b u ≤ loss p w b
  · exact e
  have := Rat.mul_pos (Rat.natCast_pos.mpr (show 0 < b.missing by omega))
    (show 0 < distance p w b u-loss p w b by grind)
  grind

theorem robustCompletion :
    ∀ m k : Nat, 0 < m → 0 < k → ∀ (p : Library m k) (w : Router m)
    (b : Record k) (u : List (Fin (k+1))), u.length = b.missing →
    distance p w.val b u ≤ loss p w.val b := by
  intro m k _ hk p w b u h
  exact completionBound p w.val b hk u h
#print axioms robustCompletion

theorem peakAttained (xs : List Rat) (c : Rat) :
    xs.foldl max c = c ∨ xs.foldl max c ∈ xs := by
  induction xs generalizing c with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    rw [List.foldl_cons,List.mem_cons]
    have := ih (max c a)
    grind

theorem nonnegDist (hk : 0 < k) (u : List (Fin (k+1))) : 0 ≤ distance p w b u := by
  have a := leOn (List.finRange k) (fun _ => 0) (magnitude p w b u)
    (by intro r; unfold magnitude; grind)
  rw [constOn,Rat.mul_zero] at a
  rw [distanceSum]
  have h := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hk)
  exact Rat.mul_nonneg (by grind) a

theorem worstGrade (hk : 0 < k) :
    ∃ j : Fin (k+1), distance p w b (List.replicate b.missing j) = loss p w b ∧
      ∀ u : List (Fin (k+1)), u.length = b.missing →
        distance p w b u ≤ distance p w b (List.replicate b.missing j) := by
  have attain : ∃ j : Fin (k+1), distance p w b (List.replicate b.missing j) = loss p w b := by
    let f := fun j => distance p w b (List.replicate b.missing j)
    rcases peakAttained ((List.finRange (k+1)).map f) 0 with h | h
    · change loss p w b = 0 at h
      have a := constantBound p w b 0
      have z := nonnegDist p w b hk (List.replicate b.missing 0)
      exact ⟨0,by grind⟩
    · obtain ⟨j,_,e⟩ := List.mem_map.mp h
      exact ⟨j,e⟩
  obtain ⟨j,e⟩ := attain
  refine ⟨j,e,?_⟩
  rw [e]
  exact completionBound p w b hk
#print axioms worstGrade

def unit (x : Rat) := 0 ≤ x ∧ x ≤ 1

theorem responseUnit (i : Fin m) (x : Text) (r : Fin k) : unit (response p i x r) := by
  have h (n : Nat) (y : Text) : unit (expectation (p.model i) x
      (fun h => if (p.grade x h).val ≤ r.val then 1 else 0) n y) := by
    induction n generalizing y with
    | zero => rw [expectation]; unfold unit; split <;> grind
    | succ n ih =>
      rw [expectation]
      have a := ih (y ++ [false])
      have b := ih (y ++ [true])
      have u := p.prob i x y
      have v : 0 ≤ 1-p.model i x y := by grind
      have l := Rat.mul_nonneg v a.1
      have t := Rat.mul_nonneg u.1 b.1
      have s := Rat.mul_le_mul_of_nonneg_left a.2 v
      have z := Rat.mul_le_mul_of_nonneg_left b.2 u.1
      unfold unit
      grind
  exact h _ _

theorem outputUnit (hw : law w) (x : Text) (r : Fin k) : unit (output p w x r) := by
  have a := leOn (List.finRange m) (fun _ => 0) (fun i => w i * response p i x r)
    (fun i => Rat.mul_nonneg (hw.1 i) (responseUnit p i x r).1)
  have b := leOn (List.finRange m) (fun i => w i * response p i x r) w
    (by
      intro i
      have := Rat.mul_le_mul_of_nonneg_left (responseUnit p i x r).2 (hw.1 i)
      grind)
  rw [constOn,Rat.mul_zero] at a
  change _ ≤ total w at b
  rw [hw.2] at b
  exact ⟨a,b⟩

theorem empiricalUnit (ys : List (Fin (k+1))) (hy : 0 < ys.length) (r : Fin k) :
    unit (((ys.filter fun y => decide (y.val ≤ r.val)).length : Rat) / ys.length) := by
  have a := List.length_filter_le (fun y : Fin (k+1) => decide (y.val ≤ r.val)) ys
  have h := Rat.natCast_pos.mpr hy
  have u := Rat.inv_pos.mpr h
  rw [Rat.div_def]
  unfold unit
  refine ⟨Rat.mul_nonneg (by grind) (by grind),?_⟩
  have v := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr a)
    (show 0 ≤ (ys.length:Rat)⁻¹ by grind)
  rw [Rat.mul_inv_cancel _ (by grind)] at v
  exact v

theorem lossUnit (hw : law w) (hk : 0 < k) : unit (loss p w b) := by
  obtain ⟨j,e,_⟩ := worstGrade p w b hk
  rw [← e]
  refine ⟨nonnegDist p w b hk _,?_⟩
  let u := List.replicate b.missing j
  have a : 0 < (b.observed ++ u).length := by simpa [u] using b.population
  have l (r : Fin k) : magnitude p w b u r ≤ 1 := by
    have v := empiricalUnit (b.observed ++ u) a r
    have s := outputUnit p w hw b.prompt r
    unfold unit at v s
    unfold magnitude deviation
    grind
  have v := leOn (List.finRange k) _ _ l
  rw [constOn,List.length_finRange,Rat.mul_one] at v
  have h := Rat.natCast_pos.mpr hk
  have s := Rat.inv_pos.mpr h
  have t := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ (k:Rat)⁻¹ by grind)
  rw [Rat.inv_mul_cancel _ (by grind)] at t
  rw [distanceSum]
  exact t

theorem tvOne (a b : Fin q → Rat) (ha : law a) (hb : law b)
    (f : Fin q → Rat) (hf : ∀ i, unit (f i)) (δ : Rat)
    (h : total (fun i => max (a i-b i) (-(a i-b i))) ≤ 2*δ) :
    total (fun i => a i*f i) ≤ total (fun i => b i*f i) + δ := by
  have pt (i) : 2*(a i*f i) + ((-2)*(b i*f i) + ((-1)*a i + b i)) ≤
      max (a i-b i) (-(a i-b i)) := by
    by_cases v : a i ≤ b i
    · have := Rat.mul_nonneg (show 0 ≤ b i-a i by grind) (hf i).1
      grind
    · have := Rat.mul_le_mul_of_nonneg_left (hf i).2 (show 0 ≤ a i-b i by grind)
      grind
  have e := leOn (List.finRange q) _ _ pt
  simp only [addOn,scaleOn] at e
  have x : sumOn (List.finRange q) a = 1 := ha.2
  have y : sumOn (List.finRange q) b = 1 := hb.2
  rw [x,y] at e
  have r := Rat.le_trans e h
  change sumOn (List.finRange q) _ ≤ sumOn (List.finRange q) _ + δ
  grind

theorem peakLe (xs : List Rat) (v : Rat) (hv : 0 ≤ v) (h : ∀ x ∈ xs, x ≤ v) :
    peak xs ≤ v := by
  rcases peakAttained xs 0 with e | e
  · unfold peak; rw [e]; exact hv
  · exact h _ e

def trainingRisk (z : World g k q) (w : Fin m → Rat) :=
  peak ((List.finRange g).map fun a =>
    total fun i => z.source a i * loss p w (z.record a i))

theorem peakTransfer (x y : Fin g → Rat) (δ : Rat) (hd : 0 ≤ δ)
    (h : ∀ a, x a ≤ y a + δ) :
    peak ((List.finRange g).map x) ≤ peak ((List.finRange g).map y) + δ := by
  have a := foldBound ((List.finRange g).map y) 0
  apply peakLe
  · unfold peak; grind
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  have v := a.2 (y i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have := h i
  unfold peak
  grind

theorem riskShift (hw : law w) (hk : 0 < k) (z : World g k q) (δ : Rat)
    (hd : 0 ≤ δ) (h : shift z δ) :
    risk p z w ≤ trainingRisk p z w + δ ∧ trainingRisk p z w ≤ risk p z w + δ := by
  have bound (a i) := lossUnit p w (z.record a i) hw hk
  constructor
  · apply peakTransfer _ _ _ hd
    intro a
    apply tvOne _ _ (z.dstLaw a) (z.srcLaw a) _ (bound a)
    have e : (fun i => max (z.future a i-z.source a i) (-(z.future a i-z.source a i))) =
        (fun i => max (z.source a i-z.future a i) (-(z.source a i-z.future a i))) := by
      funext i; grind
    rw [e]
    exact h a
  · apply peakTransfer _ _ _ hd
    intro a
    exact tvOne _ _ (z.srcLaw a) (z.dstLaw a) _ (bound a) δ (h a)
#print axioms riskShift
end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032
variable {m g k q : Nat}

theorem drawTransfer (z : World g k q) (f g' : Data g k → Rat) (d : Rat)
    (h : ∀ s, f s ≤ g' s + d) (groups : List (Fin g)) (data : Data g k) :
    draw z f groups data ≤ draw z g' groups data + d := by
  induction groups generalizing data with
  | nil => exact h data
  | cons a xs ih =>
    have v := leOn (List.finRange q)
      (fun i => z.source a i * draw z f xs ((a,z.record a i)::data))
      (fun i => z.source a i * draw z g' xs ((a,z.record a i)::data) + d*z.source a i)
      (by
        intro i
        have := Rat.mul_le_mul_of_nonneg_left (ih ((a,z.record a i)::data)) ((z.srcLaw a).1 i)
        grind)
    rw [addOn,scaleOn (List.finRange q) d] at v
    have b : sumOn (List.finRange q) (z.source a) = 1 := (z.srcLaw a).2
    rw [b,Rat.mul_one] at v
    exact v

def sourceTest (n : Nat) (p : Library m k) (z : World g k q) (A : Learner m g k) :=
  draw z (fun s => trainingRisk p z (A s).val)
    ((List.finRange g).flatMap fun a => List.replicate n a) []

theorem excessTransfer (n : Nat) (p : Library m k) (hk : 0 < k)
    (z : World g k q) (A : Learner m g k) (w : Router m) (δ : Rat)
    (hd : 0 ≤ δ) (h : shift z δ) :
    testRisk n p z A - risk p z w.val ≤
      sourceTest n p z A - trainingRisk p z w.val + 2*δ := by
  have a : testRisk n p z A ≤ sourceTest n p z A + δ :=
    drawTransfer z _ _ _ (fun s => (riskShift p _ (A s).property hk z δ hd h).1) _ _
  have b := (riskShift p _ w.property hk z δ hd h).2
  grind
#print axioms excessTransfer
end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032
variable {m g : Nat}

def kind (i : Fin m) : Fin 2 := if i.val = 0 then 0 else 1

def menu (m : Nat) : Library m 2 where
  model := fun i => pairMenu.model (kind i)
  prob := fun i => pairMenu.prob (kind i)
  grade := pairMenu.grade
  depth := pairMenu.depth

theorem menuValid (m : Nat) : restricted (menu m) :=
  ⟨rfl,fun _ _ => rfl,fun i => genuine.2.2.1 (kind i),fun i => genuine.2.2.2 (kind i)⟩

def single (y : Fin 3) : Record 2 := ⟨[],[y],0,by simp⟩

theorem two (f : Fin 2 → Rat) : total f = f 0 + f 1 := by
  have e : List.finRange 2 = [0,1] := by decide +kernel
  simp [total,e,Rat.add_zero]

theorem cutGap (w : Router m) :
    output (menu m) w.val [] 1 = 1/2 + output (menu m) w.val [] 0 := by
  have e (i : Fin m) : w.val i * response (menu m) i [] 1 =
      (1/2)*w.val i + w.val i*response (menu m) i [] 0 := by
    change w.val i * response pairMenu (kind i) [] 1 = (1/2)*w.val i +
      w.val i*response pairMenu (kind i) [] 0
    have := pairCuts
    unfold kind
    split <;> grind
  change sumOn (List.finRange m) _ = 1/2 + output (menu m) w.val [] 0
  have h : sumOn (List.finRange m) w.val = 1 := w.property.2
  simp only [e,addOn,scaleOn,h,Rat.mul_one]
  rfl

theorem completeSingle (w : Router m) (y : Fin 3) :
    loss (menu m) w.val (single y) = distance (menu m) w.val (single y) [] := by
  obtain ⟨j,e,_⟩ := worstGrade (menu m) w.val (single y) (by decide)
  exact e.symm

theorem threeLoss (w : Router m) :
    loss (menu m) w.val (single 1) = 1/4 ∧
    loss (menu m) w.val (single 0) = 3/4-output (menu m) w.val [] 0 ∧
    loss (menu m) w.val (single 2) = 1/4+output (menu m) w.val [] 0 := by
  have a := outputUnit (menu m) w.val w.property [] 0
  have b := outputUnit (menu m) w.val w.property [] 1
  have c := cutGap w
  unfold unit at a b
  simp only [completeSingle,distance,two]
  simp [single]
  grind

def fixed (j : Fin m) : Router m := by
  refine ⟨fun i => if j = i then 1 else 0,?_,?_⟩
  · intro i; dsimp only; split <;> grind
  · have aux (xs : List (Fin m)) (nd : xs.Nodup) :
        sumOn xs (fun i => if j = i then 1 else 0) = if j ∈ xs then 1 else 0 := by
      induction xs with
      | nil => simp [sumOn]
      | cons a xs ih =>
        have u := ih (List.nodup_cons.mp nd).2
        have v := (List.nodup_cons.mp nd).1
        unfold sumOn at *
        simp only [List.map_cons,List.sum_cons,u,List.mem_cons]
        grind
    exact (aux (List.finRange m) (List.nodup_finRange m)).trans (by simp)

theorem fixedCut (j : Fin m) :
    output (menu m) (fixed j).val [] 0 = response pairMenu (kind j) [] 0 := by
  let c := response pairMenu (kind j) [] 0
  have e (i : Fin m) : (fixed j).val i * response (menu m) i [] 0 = c * (fixed j).val i := by
    change (if j = i then (1:Rat) else 0)*response pairMenu (kind i) [] 0 =
      c * (if j = i then (1:Rat) else 0)
    unfold c
    split <;> grind
  have h : sumOn (List.finRange m) (fixed j).val = 1 := (fixed j).property.2
  change sumOn (List.finRange m) _ = c
  simp only [e,scaleOn,h,Rat.mul_one]

def binaryLaw (δ : Rat) (i : Fin 2) := if i.val = 0 then 1-δ else δ

theorem binaryValid (δ : Rat) (hd : unit δ) : law (binaryLaw δ) := by
  unfold unit at hd
  constructor
  · intro i; unfold binaryLaw; split <;> grind
  · rw [two]; simp [binaryLaw]; grind

def shifted (g : Nat) (δ : Rat) (hd : unit δ) (y : Fin 3) : World g 2 2 where
  record := fun _ i => single (if i.val = 0 then 1 else y)
  source := fun _ => binaryLaw 0
  future := fun _ => binaryLaw δ
  srcLaw := fun _ => binaryValid _ (by unfold unit; grind)
  dstLaw := fun _ => binaryValid _ hd

theorem shiftedTV (g : Nat) (δ : Rat) (hd : unit δ) (y : Fin 3) :
    shift (shifted g δ hd y) δ := by
  intro a
  rw [two]
  unfold unit at hd
  simp [shifted,binaryLaw]
  grind

theorem shiftedRisk (hg : 0 < g) (δ : Rat) (hd : unit δ) (y : Fin 3) (w : Router m) :
    risk (menu m) (shifted g δ hd y) w.val =
      (1-δ)*(1/4) + δ*loss (menu m) w.val (single y) := by
  let c := (1-δ)*(1/4) + δ*loss (menu m) w.val (single y)
  have v := (lossUnit (menu m) w.val (single y) w.property (by decide)).1
  have l := Rat.mul_nonneg hd.1 v
  have u := hd.2
  have pos : 0 ≤ c := by unfold c; grind
  have e (a : Fin g) : total (fun i => (shifted g δ hd y).future a i *
      loss (menu m) w.val ((shifted g δ hd y).record a i)) = c := by
    rw [two]
    simp [shifted,binaryLaw,c,(threeLoss w).1]
  unfold risk
  simp only [e]
  have h : c ∈ (List.finRange g).map (fun _ => c) :=
    List.mem_map.mpr ⟨⟨0,hg⟩,List.mem_finRange _,rfl⟩
  have a := (foldBound _ 0).2 c h
  have b := peakLe c pos (by intro z hz; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; exact Rat.le_refl)
    (xs := (List.finRange g).map (fun _ => c))
  change peak ((List.finRange g).map (fun _ => c)) = c
  unfold peak at *
  grind

def middleSample (as : List (Fin g)) (s : Data g 2) :=
  as.foldl (fun xs a => (a,single 1)::xs) s

theorem shiftedDraw (δ : Rat) (hd : unit δ) (y : Fin 3) (f : Data g 2 → Rat)
    (as : List (Fin g)) (s : Data g 2) :
    draw (shifted g δ hd y) f as s = f (middleSample as s) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [draw,two,ih,ih]
    simp [shifted,binaryLaw,middleSample,Rat.add_zero]
    <;> grind

theorem shiftLower (n : Nat) (hm : 2 ≤ m) (hg : 0 < g) (δ : Rat) (hd : unit δ) :
    ∃ p : Library m 2, restricted p ∧ ∀ A : Learner m g 2,
      ∃ z : World g 2 2, shift z δ ∧
        (∀ a i, (z.record a i).missing = 0) ∧
        ∃ w : Router m, δ/8 ≤ testRisk n p z A - risk p z w.val := by
  refine ⟨menu m,menuValid m,?_⟩
  intro A
  let u := A (middleSample ((List.finRange g).flatMap fun a => List.replicate n a) [])
  have eq (y : Fin 3) (w : Router m) :
      testRisk n (menu m) (shifted g δ hd y) A - risk (menu m) (shifted g δ hd y) w.val =
      δ*(loss (menu m) u.val (single y) - loss (menu m) w.val (single y)) := by
    unfold testRisk
    rw [shiftedDraw]
    change risk (menu m) _ u.val - _ = _
    rw [shiftedRisk hg,shiftedRisk hg]
    grind
  by_cases h : output (menu m) u.val [] 0 ≤ 1/4
  · let i : Fin m := ⟨0,by omega⟩
    refine ⟨shifted g δ hd 0,shiftedTV _ _ _ _,fun _ _ => rfl,fixed i,?_⟩
    rw [eq,(threeLoss u).2.1,(threeLoss (fixed i)).2.1,fixedCut]
    have a : response pairMenu (kind i) [] 0 = 3/8 := pairCuts.1
    have := Rat.mul_le_mul_of_nonneg_left h hd.1
    rw [a]
    grind
  · let i : Fin m := ⟨1,by omega⟩
    refine ⟨shifted g δ hd 2,shiftedTV _ _ _ _,fun _ _ => rfl,fixed i,?_⟩
    rw [eq,(threeLoss u).2.2,(threeLoss (fixed i)).2.2,fixedCut]
    have a : response pairMenu (kind i) [] 0 = 1/8 := pairCuts.2.2.1
    have := Rat.mul_le_mul_of_nonneg_left (show 1/4 ≤ output (menu m) u.val [] 0 by grind) hd.1
    rw [a]
    grind
#print axioms shiftLower
end Boundless.Curated.CS_J_FAIR_0032
