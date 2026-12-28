import Init

/-! CS-H-CI-0107. Prompt order and limited feedback in rooted causal discovery.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_H_CI_0107

inductive Shape where
  | path | star

-- n edges, n+1 possible roots. Index i denotes (i,i+1) on the path
-- and (0,i+1) on the star. True means the higher endpoint is the parent.
def edge {n : Nat} (s : Shape) (root : Fin (n+1)) (i : Fin n) : Bool :=
  match s with
  | .path => decide (i.val < root.val)
  | .star => decide (root.val = i.val+1)

structure Query (n : Nat) where
  link : Fin n
  reversed : Bool

abbrev History (n : Nat) := List (Query n × Bool)

-- Probabilities refer to answers recoded to the canonical edge direction.
-- The channel can react to past calls but cannot see future private coins.
abbrev Channel (n : Nat) := History n → Query n → Rat

variable {n : Nat}

def valid (s : Shape) (root : Fin (n+1)) (γ : Rat) (p : Channel n) :=
  (∀ h x, 0 ≤ p h x ∧ p h x ≤ 1) ∧
  ∀ h i, let sum := p h ⟨i,false⟩ + p h ⟨i,true⟩
         if edge s root i then 1+2*γ ≤ sum else sum ≤ 1-2*γ

-- A batch is committed before any of its answers are revealed.
inductive Plan (n : Nat) where
  | report (root : Fin (n+1))
  | batch (calls : List (Query n)) (next : History n → Plan n)

def legal (paired : Bool) : Plan n → Nat → Nat → Prop
  | .report _,_,_ => True
  | .batch _ _,0,_ => False
  | .batch calls next,r+1,t =>
      calls.length ≤ t ∧ (∀ x ∈ calls, paired = false → x.reversed = false) ∧
      ∀ h, legal paired (next h) r (t-calls.length)

def runBatch (p : Channel n) (f : History n → Rat) :
    List (Query n) → History n → Rat
  | [],h => f h
  | x::xs,h =>
    p h x * runBatch p f xs ((x,true)::h) +
    (1-p h x) * runBatch p f xs ((x,false)::h)

def success (p : Channel n) (root : Fin (n+1)) : Plan n → History n → Rat
  | .report j,_ => if j = root then 1 else 0
  | .batch calls next,h => runBatch p (fun b => success p root (next b) b) calls h

-- A private finite seed chooses an entire contingent strategy.
structure Strategy (n : Nat) where
  seeds : Nat
  weight : Fin seeds → Rat
  nonneg : ∀ i, 0 ≤ weight i
  normalized : ((List.finRange seeds).map weight).sum = 1
  plan : Fin seeds → Plan n

def wins (n : Nat) (s : Shape) (γ : Rat) (paired : Bool) (r t : Nat) :=
  ∃ A : Strategy n, (∀ i, legal paired (A.plan i) r t) ∧
    ∀ (root : Fin (n+1)) (p : Channel n), valid s root γ p →
      (3:Rat)/4 ≤ ((List.finRange A.seeds).map fun i =>
        A.weight i * success p root (A.plan i) []).sum

-- t is the minimum worst-case number of individual calls at this round cap.
def sharp (n : Nat) (s : Shape) (γ c C : Rat) (r scale : Nat) :=
  ∃ t : Nat, wins n s γ true r t ∧ (∀ b, wins n s γ true r b → t ≤ b) ∧
    c * scale ≤ γ^2 * t ∧ γ^2 * t ≤ C * scale

-- One ideal intervention at v reveals all edge directions incident to v.
def touches (s : Shape) (v : Fin (n+1)) (i : Fin n) :=
  v.val = i.val+1 ∨ v.val = (match s with | .star => 0 | .path => i.val)

def separates (s : Shape) (vs : List (Fin (n+1))) :=
  ∀ a b : Fin (n+1), a ≠ b →
    ∃ v ∈ vs, ∃ i : Fin n, touches s v i ∧ edge s a i ≠ edge s b i

def interventionCost (n : Nat) (s : Shape) (t : Nat) :=
  (∃ vs : List (Fin (n+1)), vs.length = t ∧ separates s vs) ∧
  ∀ vs : List (Fin (n+1)), separates s vs → t ≤ vs.length

/-- Minimax query complexity at success 3/4. For unrestricted feedback,
a strategy with t calls needs at most t nonempty batches. -/
def sequential (n : Nat) (s : Shape) (γ c C : Rat) (scale : Nat) :=
  ∃ t, wins n s γ true t t ∧ (∀ b, wins n s γ true b b → t ≤ b) ∧
    c * scale ≤ γ^2 * t ∧ γ^2 * t ≤ C * scale

def OpenProblem : Prop :=
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
  ∀ (n : Nat) (γ : Rat), 4 ≤ n → 0 < γ → γ ≤ 1/4 →
    (∀ s r t, ¬ wins n s γ false r t) ∧
    sharp n .path γ c C 1 n ∧
    (∀ d : Nat, d^2 ≤ n → n < (d+1)^2 → sharp n .path γ c C 2 d) ∧
    sequential n .path γ c C (Nat.log2 n) ∧
    sharp n .star γ c C 1 (n * Nat.log2 n) ∧
    sharp n .star γ c C 2 (n * (1 + Nat.log2 (Nat.log2 n))) ∧
    sequential n .star γ c C n ∧
    interventionCost n .path ((n+1)/2) ∧ interventionCost n .star 1

end Boundless.Curated.CS_H_CI_0107

namespace Boundless.Curated.CS_H_CI_0107
variable {n : Nat}

def masked (s : Shape) (a : Fin (n+1)) : Channel n := fun _ x =>
  if x.reversed then (if edge s a x.link then 1 else 0) else 1/2

theorem maskedValid (s : Shape) (a : Fin (n+1)) (γ : Rat) (small : γ ≤ 1/4) :
    valid s a γ (masked s a) := by
  constructor
  · intro h x
    unfold masked
    split <;> try split
    all_goals grind
  · intro h i
    cases e : edge s a i <;> simp [masked,e] <;> grind

def blind : Channel n := fun _ _ => 1/2

theorem blindEq (s : Shape) (a : Fin (n+1)) (p : Plan n) (r t : Nat)
    (hp : legal false p r t) (h : History n) :
    success (masked s a) a p h = success blind a p h := by
  induction p generalizing r t h with
  | report => rfl
  | batch calls next ih =>
    cases r with
    | zero => cases hp
    | succ r =>
      rw [legal] at hp
      have cont (u : History n) := ih u r (t-calls.length) (hp.2.2 u) u
      have allowed := hp.2.1
      rw [success,success]
      clear hp ih
      induction calls generalizing h with
      | nil => exact cont h
      | cons x xs step =>
        have e := allowed x (by simp) rfl
        have b (z : History n) := step z (fun y hy => allowed y (List.mem_cons_of_mem x hy))
        simp only [runBatch,masked,blind,e,Bool.false_eq_true,ite_false] at b ⊢
        simp only [b]

theorem twoRoots (a b : Fin (n+1)) (ne : a ≠ b) (p : Plan n) (h : History n) :
    success blind a p h + success blind b p h ≤ 1 := by
  induction p generalizing h with
  | report i => simp only [success]; split <;> split <;> grind
  | batch calls next ih =>
    rw [success,success]
    induction calls generalizing h with
    | nil => exact ih h h
    | cons x xs step =>
      have u := step ((x,true)::h)
      have v := step ((x,false)::h)
      simp only [runBatch,blind] at u v ⊢
      grind

theorem oneOrder (s : Shape) (γ : Rat) (small : γ ≤ 1/4) (hn : 4 ≤ n) (r t : Nat) :
    ¬ wins n s γ false r t := by
  rintro ⟨A,h,w⟩
  let a : Fin (n+1) := ⟨0,by omega⟩
  let b : Fin (n+1) := ⟨1,by omega⟩
  have bound (is : List (Fin A.seeds)) :
      (is.map fun i => A.weight i * success (masked s a) a (A.plan i) []).sum +
      (is.map fun i => A.weight i * success (masked s b) b (A.plan i) []).sum ≤
        (is.map A.weight).sum := by
    induction is with
    | nil => simp; grind
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,blindEq s a _ r t (h i),blindEq s b _ r t (h i)]
      have le := twoRoots a b (by intro e; have := congrArg Fin.val e; simp [a,b] at this) (A.plan i) []
      have pos := A.nonneg i
      have prod := Rat.mul_le_mul_of_nonneg_left le pos
      grind
  have v := bound (List.finRange A.seeds)
  rw [A.normalized] at v
  have u := w a _ (maskedValid s a γ small)
  have z := w b _ (maskedValid s b γ small)
  grind
#print axioms oneOrder

theorem starCost (hn : 4 ≤ n) : interventionCost n .star 1 := by
  constructor
  · refine ⟨[0],rfl,?_⟩
    intro a b ne
    by_cases ha : a.val = 0
    · refine ⟨0,by simp,⟨b.val-1,by omega⟩,.inr rfl,?_⟩
      simp [edge]; omega
    · refine ⟨0,by simp,⟨a.val-1,by omega⟩,.inr rfl,?_⟩
      simp [edge]; omega
  · intro vs sep
    have e := sep ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
    cases vs <;> simp_all

theorem pathCost (n : Nat) : interventionCost n .path ((n+1)/2) := by
  let d := (n+1)/2
  let vertex (i : Fin d) : Fin (n+1) := ⟨2*i.val+1,by omega⟩
  constructor
  · refine ⟨(List.finRange d).map vertex,by simp [d],?_⟩
    intro a b ne
    let j := min a.val b.val
    have hj : j < n := by unfold j; omega
    let i : Fin d := ⟨j/2,by omega⟩
    refine ⟨vertex i,List.mem_map.mpr ⟨i,by simp,rfl⟩,⟨j,hj⟩,?_,?_⟩
    · simp [touches,vertex,i]; omega
    · simp [edge,j]; omega
  · intro vs sep
    have count (l u : List Nat) (h : l.Nodup) (sub : l ⊆ u) : l.length ≤ u.length := by
      induction l generalizing u with
      | nil => simp
      | cons a l ih =>
        obtain ⟨x,y,rfl⟩ := List.append_of_mem (sub (by simp : a ∈ a::l))
        rw [List.nodup_cons] at h
        have e : l ⊆ x++y := by
          intro b hb
          have hu := sub (List.mem_cons_of_mem a hb)
          have ne : b ≠ a := by intro eq; subst b; exact h.1 hb
          simpa [ne] using hu
        have v := ih _ h.2 e
        simp at v ⊢
        omega
    have all : List.range d ⊆ vs.map (fun v => v.val/2) := by
      intro j hj
      have h := List.mem_range.mp hj
      obtain ⟨v,hv,i,e,neq⟩ := sep ⟨2*j,by omega⟩ ⟨2*j+1,by omega⟩ (by simp)
      simp [edge] at neq
      simp [touches] at e
      exact List.mem_map.mpr ⟨v,hv,by omega⟩
    simpa [d] using count _ _ List.nodup_range all
#print axioms starCost
#print axioms pathCost
end Boundless.Curated.CS_H_CI_0107

namespace Boundless.Curated.CS_H_CI_0107
namespace Lower
variable {n : Nat}
abbrev Root (n : Nat) := Fin (n+1)
def coin (s : Shape) (a : Root n) (γ : Rat) : Channel n :=
  fun _ x => if edge s a x.link then 1/2+γ else 1/2-γ

def law (p : Channel n) := ∀ h x, 0 ≤ p h x ∧ p h x ≤ 1
def margin (γ : Rat) := 0 < γ ∧ γ ≤ 1/4

theorem admissible (s : Shape) (a : Root n) {γ : Rat} (hg : margin γ) :
    valid s a γ (coin s a γ) := by
  unfold margin at hg
  constructor
  · intro h x; unfold coin; split <;> grind
  · intro h i; simp only [coin]; split <;> grind

theorem sq (x : Rat) : 0 ≤ x^2 := by
  rw [Rat.pow_succ,Rat.pow_one]
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

theorem mix (p x y : Rat) (hp : 0 ≤ p ∧ p ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ p*x+(1-p)*y ∧ p*x+(1-p)*y ≤ 1 := by
  have hn : 0 ≤ 1-p := by grind
  have := Rat.mul_nonneg hp.1 hx.1
  have := Rat.mul_nonneg hn hy.1
  have := Rat.mul_le_mul_of_nonneg_left hx.2 hp.1
  have := Rat.mul_le_mul_of_nonneg_left hy.2 hn
  grind

theorem runUnit (p : Channel n) (hp : law p) (f : History n → Rat)
    (hf : ∀ h, 0 ≤ f h ∧ f h ≤ 1) (xs : List (Query n)) (h : History n) :
    0 ≤ runBatch p f xs h ∧ runBatch p f xs h ≤ 1 := by
  induction xs generalizing h with
  | nil => exact hf h
  | cons x xs ih => exact mix _ _ _ (hp h x) (ih _) (ih _)

theorem good (p : Channel n) (hp : law p) (a : Root n) (T : Plan n) (h : History n) :
    0 ≤ success p a T h ∧ success p a T h ≤ 1 := by
  induction T generalizing h with
  | report j => rw [success]; split <;> grind
  | batch xs next ih => exact runUnit p hp _ (fun b => ih b b) xs h

-- One step of a change of law, charging cost only in the reference world.
theorem squareStep (p q u v γ : Rat) (hp : 1/4 ≤ p ∧ p ≤ 3/4)
    (hq : 0 ≤ q ∧ q ≤ 1) (diff : -2*γ ≤ q-p ∧ q-p ≤ 2*γ)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    (q*u+(1-q)*v)^2 ≤ p*u^2+(1-p)*v^2+32*γ^2 := by
  let x := q*u+(1-q)*v
  let y := p*u+(1-p)*v
  have a := mix q u v hq hu hv
  have b := mix p u v (by grind) hu hv
  have k : 0 ≤ x+y ∧ x+y ≤ 2 := by unfold x y; grind
  have e : x^2-y^2 = (q-p)*(u-v)*(x+y) := by unfold x y; grind
  have r : ((q-p)*(x+y))^2 ≤ 16*γ^2 := by
    have d := Rat.mul_nonneg (show 0 ≤ 2*γ-(q-p) by grind) (show 0 ≤ 2*γ+(q-p) by grind)
    have f := Rat.mul_nonneg (show 0 ≤ 2-(x+y) by grind) (show 0 ≤ 2+(x+y) by grind)
    have t := Rat.mul_le_mul_of_nonneg_right (show (q-p)^2 ≤ 4*γ^2 by grind) (sq (x+y))
    have z := Rat.mul_le_mul_of_nonneg_left (show (x+y)^2 ≤ 4 by grind) (sq γ)
    grind
  have c : x^2-y^2 ≤ (u-v)^2/8 + 32*γ^2 := by
    rw [e]
    have := sq ((u-v)-4*(q-p)*(x+y))
    grind
  have d : y^2+(u-v)^2/8 ≤ p*u^2+(1-p)*v^2 := by
    have z := Rat.mul_nonneg (show 0 ≤ p-1/4 by grind) (show 0 ≤ 3/4-p by grind)
    have := Rat.mul_le_mul_of_nonneg_right (show 1/8 ≤ p*(1-p) by grind) (sq (u-v))
    unfold y
    grind
  change x^2 ≤ _
  grind
#print axioms squareStep

def uses (i : Fin n) : List (Query n) → Rat
  | [] => 0
  | x::xs => (if i = x.link then 1 else 0) + uses i xs

def count (p : Channel n) (i : Fin n) : Plan n → History n → Rat
  | .report _,_ => 0
  | .batch xs next,h => uses i xs + runBatch p (fun b => count p i (next b) b) xs h

theorem runCharge (p q : Channel n) (i : Fin n) (γ : Rat)
    (hp : ∀ h x, 1/4 ≤ p h x ∧ p h x ≤ 3/4) (hq : law q)
    (hd : ∀ h x, -2*γ ≤ q h x-p h x ∧ q h x-p h x ≤ 2*γ)
    (same : ∀ h x, i ≠ x.link → p h x = q h x)
    (f g c : History n → Rat) (hg : ∀ h, 0 ≤ g h ∧ g h ≤ 1)
    (base : ∀ h, f h + (g h)^2 ≤ 1 + 32*γ^2*c h)
    (xs : List (Query n)) (h : History n) :
    runBatch p f xs h + (runBatch q g xs h)^2 ≤
      1 + 32*γ^2*(uses i xs + runBatch p c xs h) := by
  induction xs generalizing h with
  | nil => simpa [uses,runBatch,Rat.zero_add] using base h
  | cons x xs ih =>
    let a := (x,true)::h
    let b := (x,false)::h
    have t := hp h x
    have l := Rat.mul_le_mul_of_nonneg_left (ih a) (show 0 ≤ p h x by grind)
    have r := Rat.mul_le_mul_of_nonneg_left (ih b) (show 0 ≤ 1-p h x by grind)
    have u := runUnit q hq g hg xs a
    have v := runUnit q hq g hg xs b
    have step : (runBatch q g (x::xs) h)^2 ≤
        p h x*(runBatch q g xs a)^2 + (1-p h x)*(runBatch q g xs b)^2 +
          32*γ^2*(if i = x.link then 1 else 0) := by
      by_cases eq : i = x.link
      · rw [show (if i = x.link then (1:Rat) else 0) = 1 by grind,Rat.mul_one]
        exact squareStep _ _ _ _ _ t (hq h x) (hd h x) u v
      · have w := squareStep _ _ _ _ 0 t (hq h x) (by rw [same h x eq]; grind) u v
        rw [show (if i = x.link then (1:Rat) else 0) = 0 by grind,Rat.mul_zero]
        change (q h x*runBatch q g xs a+(1-q h x)*runBatch q g xs b)^2 ≤ _
        grind
    simp only [runBatch,uses] at step ⊢
    simp only [a,b] at l r step
    grind

theorem pairCharge (s : Shape) (a b : Root n) (i : Fin n) (γ : Rat) (hg : margin γ)
    (ne : a ≠ b) (same : ∀ j, i ≠ j → edge s a j = edge s b j)
    (T : Plan n) (h : History n) :
    success (coin s a γ) a T h + (success (coin s b γ) b T h)^2 ≤
      1 + 32*γ^2*count (coin s a γ) i T h := by
  induction T generalizing h with
  | report j => simp only [success,count]; split <;> split <;> grind
  | batch xs next ih =>
    rw [success,success,count]
    apply runCharge
    · intro t x; unfold coin; unfold margin at hg; split <;> grind
    · exact (admissible s b hg).1
    · intro t x; unfold coin; unfold margin at hg; split <;> split <;> grind
    · intro t x e; unfold coin; rw [same x.link e]
    · exact fun t => good _ (admissible s b hg).1 b (next t) t
    · exact fun t => ih t t
#print axioms pairCharge

def total {m : Nat} (f : Fin m → Rat) := ((List.finRange m).map f).sum
variable {m k : Nat}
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

def avg (A : Strategy n) (f : Plan n → Rat) :=
  total fun i => A.weight i * f (A.plan i)
theorem avgAdd (A : Strategy n) (f g : Plan n → Rat) :
    avg A (fun T => f T + g T) = avg A f + avg A g := by simp only [avg,Rat.mul_add,add]
theorem avgScale (A : Strategy n) (c : Rat) (f : Plan n → Rat) :
    avg A (fun T => c*f T) = c*avg A f := by
  unfold avg
  rw [← scale c]
  congr 1; funext i; grind
theorem avgConst (A : Strategy n) (c : Rat) : avg A (fun _ => c) = c := by
  have h : total A.weight = 1 := A.normalized
  simp only [avg,Rat.mul_comm _ c,scale,h,Rat.mul_one]
theorem avgMono (A : Strategy n) (f g : Plan n → Rat)
    (h : ∀ i, f (A.plan i) ≤ g (A.plan i)) : avg A f ≤ avg A g :=
  mono _ _ (fun i => Rat.mul_le_mul_of_nonneg_left (h i) (A.nonneg i))
theorem avgSum (A : Strategy n) (f : Fin m → Plan n → Rat) :
    total (fun j => avg A (f j)) = avg A (fun T => total (fun j => f j T)) := by
  unfold avg
  rw [swap (fun j i => A.weight i * f j (A.plan i))]
  simp only [scale]

theorem sumUses (xs : List (Query n)) : total (fun i => uses i xs) = xs.length := by
  induction xs with
  | nil => simp [uses,const]
  | cons x xs ih =>
    simp only [uses,add,List.length_cons,Rat.natCast_add]
    rw [pick x.link (fun _ => 1),ih]
    grind

theorem runSum (p : Channel n) (f : Fin m → History n → Rat)
    (xs : List (Query n)) (h : History n) :
    total (fun i => runBatch p (f i) xs h) =
    runBatch p (fun u => total (fun i => f i u)) xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => simp only [runBatch,add,scale,ih]

theorem runCap (p : Channel n) (hp : law p) (f : History n → Rat) (c : Rat)
    (hf : ∀ h, f h ≤ c) (xs : List (Query n)) (h : History n) :
    runBatch p f xs h ≤ c := by
  induction xs generalizing h with
  | nil => exact hf h
  | cons x xs ih =>
    have a := hp h x
    have := Rat.mul_le_mul_of_nonneg_left (ih ((x,true)::h)) a.1
    have := Rat.mul_le_mul_of_nonneg_left (ih ((x,false)::h)) (show 0 ≤ 1-p h x by grind)
    rw [runBatch]; grind

theorem sumCount (p : Channel n) (hp : law p) (T : Plan n) (r t : Nat) (l : legal true T r t)
    (h : History n) : total (fun i => count p i T h) ≤ (t:Rat) := by
  induction T generalizing h r t with
  | report j => simp only [count,const]; grind
  | batch xs next ih =>
    cases r with
    | zero => cases l
    | succ r =>
      rw [legal] at l
      simp only [count,add,sumUses]
      rw [runSum p (fun i u => count p i (next u) u)]
      have v := runCap p hp _ ((t-xs.length:Nat):Rat)
        (fun u => ih u r _ (l.2.2 u) u) xs h
      have e := congrArg (fun a : Nat => (a:Rat)) (Nat.add_sub_of_le l.1)
      rw [Rat.natCast_add] at e
      grind
#print axioms sumCount

def accurate (A : Strategy n) (s : Shape) (γ : Rat) :=
  ∀ a : Root n, ∀ p : Channel n, valid s a γ p → 3/4 ≤ avg A (fun T => success p a T [])

theorem edgeBudget (A : Strategy n) (s : Shape) (γ : Rat) (hg : margin γ)
    (win : accurate A s γ) (i : Fin n) (a b : Root n)
    (ne : a ≠ b) (same : ∀ j, i ≠ j → edge s a j = edge s b j) :
    1/4 ≤ 32*γ^2*avg A (fun T => count (coin s a γ) i T []) := by
  have pt (T : Plan n) :
      success (coin s a γ) a T [] + success (coin s b γ) b T [] ≤
      5/4 + 32*γ^2*count (coin s a γ) i T [] := by
    have := pairCharge s a b i γ hg ne same T []
    have := sq (success (coin s b γ) b T [] - 1/2)
    grind
  have l := avgMono A (fun T => success (coin s a γ) a T [] + success (coin s b γ) b T [])
    (fun T => 5/4 + 32*γ^2*count (coin s a γ) i T []) (fun j => pt (A.plan j))
  rw [avgAdd,avgAdd,avgScale,avgConst] at l
  have := win a _ (admissible s a hg)
  have := win b _ (admissible s b hg)
  grind

theorem aggregate (A : Strategy n) (r t : Nat) (l : ∀ j, legal true (A.plan j) r t)
    (γ : Rat) (p : Channel n) (hp : law p)
    (low : ∀ i, 1/4 ≤ 32*γ^2*avg A (fun T => count p i T [])) :
    (n:Rat)/128 ≤ γ^2*t := by
  have h := mono _ _ low
  rw [const,scale,avgSum A (fun i T => count p i T [])] at h
  have v := avgMono A (fun T => total (fun i => count p i T [])) (fun _ => (t:Rat)) (fun j => sumCount p hp (A.plan j) r t (l j) [])
  rw [avgConst] at v
  have := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ 32*γ^2 by have := sq γ; grind)
  grind

theorem starLower (γ : Rat) (hg : margin γ) (r t : Nat) (win : wins n .star γ true r t) :
    (n:Rat)/128 ≤ γ^2*t := by
  obtain ⟨A,l,w⟩ := win
  apply aggregate A r t l γ (coin .star 0 γ) (admissible .star 0 hg).1
  intro i
  apply edgeBudget A .star γ hg w i 0 i.succ (Fin.succ_ne_zero i).symm
  intro j ne
  simp [edge]
  omega

theorem noContinuation (p : Channel n) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 0 t) (h : History n) : count p i T h = 0 := by
  cases T with
  | report => rfl
  | batch => cases l

theorem oneBatch (p q : Channel n) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 1 t) : count p i T [] = count q i T [] := by
  cases T with
  | report => rfl
  | batch xs next =>
    rw [legal] at l
    have h (c : Channel n) : runBatch c (fun u => count c i (next u) u) xs [] = 0 := by
      have z : (fun u => count c i (next u) u) = fun _ => 0 :=
        funext fun u => noContinuation c i _ _ (l.2.2 u) u
      rw [z]
      suffices ∀ ys h, runBatch c (fun _ => 0) ys h = 0 from this xs []
      intro ys
      induction ys with
      | nil => intro; rfl
      | cons y ys ih => intro b; rw [runBatch,ih,ih]; grind
    rw [count,count,h,h]

theorem pathLower (γ : Rat) (hg : margin γ) (t : Nat) (win : wins n .path γ true 1 t) :
    (n:Rat)/128 ≤ γ^2*t := by
  obtain ⟨A,l,w⟩ := win
  apply aggregate A 1 t l γ blind (by intro h x; unfold blind; grind)
  intro i
  have u := edgeBudget A .path γ hg w i i.castSucc i.succ
    (by intro e; have := congrArg Fin.val e; simp at this) (by
      intro j ne
      simp [edge]
      omega)
  have e : avg A (fun T => count (coin .path i.castSucc γ) i T []) =
      avg A (fun T => count blind i T []) := by
    unfold avg
    congr 1
    funext j
    dsimp only
    rw [oneBatch _ blind _ _ _ (l j)]
  rw [e] at u
  exact u
#print axioms starLower
#print axioms pathLower
end Lower
end Boundless.Curated.CS_H_CI_0107

namespace Boundless.Curated.CS_H_CI_0107.Lower
variable {n m : Nat}

def B (γ : Rat) : Rat := 1+128*γ^2
theorem bOne (γ : Rat) : 1 ≤ B γ := by have := sq γ; unfold B; grind
theorem bPos (γ : Rat) (t : Nat) : 0 < (B γ)^t := Rat.pow_pos (by have := bOne γ; grind)

theorem mulAux (x d a₀ γ M : Rat) (var : x^2+d^2/8 ≤ M) (a : a₀^2 ≤ 4*γ^2) :
    (x+a₀*d)^2 ≤ B γ*M := by
  have s := sq x
  have t := sq d
  have z := sq (d-16*a₀*x)
  have l := Rat.mul_le_mul_of_nonneg_right a s
  have h := Rat.mul_le_mul_of_nonneg_right a t
  have w := Rat.mul_le_mul_of_nonneg_left (show 8*x^2+d^2 ≤ 8*M by grind) (sq γ)
  have := Rat.mul_nonneg (sq γ) t
  have := Rat.mul_nonneg (sq γ) s
  change _ ≤ (1+128*γ^2)*M
  grind

theorem mulStep (p q u v γ : Rat) (hp : 1/4 ≤ p ∧ p ≤ 3/4)
    (diff : -2*γ ≤ q-p ∧ q-p ≤ 2*γ) :
    (q*u+(1-q)*v)^2 ≤ B γ*(p*u^2+(1-p)*v^2) := by
  let x := p*u+(1-p)*v
  let d := u-v
  let M := p*u^2+(1-p)*v^2
  have var : x^2+d^2/8 ≤ M := by
    have z := Rat.mul_nonneg (show 0 ≤ p-1/4 by grind) (show 0 ≤ 3/4-p by grind)
    have := Rat.mul_le_mul_of_nonneg_right (show 1/8 ≤ p*(1-p) by grind) (sq (u-v))
    unfold x d M; grind
  have a : (q-p)^2 ≤ 4*γ^2 := by
    have := Rat.mul_nonneg (show 0 ≤ 2*γ-(q-p) by grind) (show 0 ≤ 2*γ+(q-p) by grind)
    grind
  have e : q*u+(1-q)*v = x+(q-p)*d := by unfold x d; grind
  rw [e]
  exact mulAux x d (q-p) γ M var a

theorem powAdd (x : Rat) (a b : Nat) : x^(a+b) = x^a*x^b := by
  induction b with
  | zero => simp [Rat.pow_zero,Rat.mul_one]
  | succ b ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ x b]; grind

theorem powMono (x : Rat) (h : 1 ≤ x) (a b : Nat) (l : a ≤ b) : x^a ≤ x^b := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Rat.le_refl
  | succ b ih =>
    by_cases e : a = b+1
    · subst a; exact Rat.le_refl
    have u := ih (by omega)
    have p : 0 < x^b := Rat.pow_pos (by grind)
    have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ x^b by grind)
    rw [Rat.pow_succ]; grind

def hits (pick : Query n → Bool) : List (Query n) → Nat
  | [] => 0
  | x::xs => hits pick xs + if pick x then 1 else 0

theorem runSquare (p q : Channel n) (pick : Query n → Bool) (γ : Rat)
    (hp : ∀ h x, 1/4 ≤ p h x ∧ p h x ≤ 3/4)
    (hd : ∀ h x, -2*γ ≤ q h x-p h x ∧ q h x-p h x ≤ 2*γ)
    (same : ∀ h x, pick x = false → p h x = q h x)
    (f g : History n → Rat) (t : Nat) (base : ∀ h, (g h)^2 ≤ (B γ)^t*f h)
    (xs : List (Query n)) (h : History n) :
    (runBatch q g xs h)^2 ≤ (B γ)^(t+hits pick xs)*runBatch p f xs h := by
  induction xs generalizing h with
  | nil => exact base h
  | cons x xs ih =>
    let a := (x,true)::h
    let b := (x,false)::h
    have u := hp h x
    have l := Rat.mul_le_mul_of_nonneg_left (ih a) (show 0 ≤ p h x by grind)
    have r := Rat.mul_le_mul_of_nonneg_left (ih b) (show 0 ≤ 1-p h x by grind)
    have z : p h x*(runBatch q g xs a)^2 + (1-p h x)*(runBatch q g xs b)^2 ≤
        (B γ)^(t+hits pick xs)*runBatch p f (x::xs) h := by
      rw [runBatch]; simp only [a,b] at l r ⊢; grind
    rw [hits,← Nat.add_assoc]
    cases e : pick x with
    | false =>
      have s := mulStep (p h x) (q h x) (runBatch q g xs a) (runBatch q g xs b) 0 u (by rw [same h x e]; grind)
      rw [show B 0 = 1 by unfold B; grind,Rat.one_mul] at s
      exact Rat.le_trans s z
    | true =>
      have s := mulStep (p h x) (q h x) (runBatch q g xs a) (runBatch q g xs b) γ u (hd h x)
      have w := Rat.mul_le_mul_of_nonneg_left z (show 0 ≤ B γ by have := bOne γ; grind)
      change (runBatch q g (x::xs) h)^2 ≤ (B γ)^(t+hits pick xs+1)*runBatch p f (x::xs) h
      rw [Rat.pow_succ (B γ),Rat.mul_comm _ (B γ),Rat.mul_assoc]
      exact Rat.le_trans s w
#print axioms runSquare

def sel (i : Fin n) (x : Query n) := decide (i = x.link)
def first (i : Fin n) : Plan n → Nat
  | .report _ => 0
  | .batch xs _ => hits (sel i) xs

theorem firstSum (T : Plan n) (t : Nat) (l : legal true T 1 t) :
    total (fun i => (first i T:Rat)) ≤ (t:Rat) := by
  cases T with
  | report => simp only [first,const]; grind
  | batch xs next =>
    have eq (i : Fin n) (ys : List (Query n)) : (hits (sel i) ys:Rat) = uses i ys := by
      induction ys with
      | nil => simp [hits,uses]
      | cons x ys ih => simp only [hits,uses,Rat.natCast_add,ih,sel,decide_eq_true_eq]; split <;> grind
    simp only [first,eq,sumUses]
    rw [legal] at l
    exact Rat.natCast_le_natCast.mpr l.1

theorem leafSqAt (γ : Rat) (hg : margin γ) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 1 t) (u : History n) :
    (success (coin .star i.succ γ) i.succ T u)^2 ≤
    (B γ)^(first i T)*success (coin .star 0 γ) i.succ T u := by
  cases T with
  | report => simp only [success,first,Rat.pow_zero]; split <;> grind
  | batch xs next =>
    rw [legal] at l
    rw [success,success,first,← Nat.zero_add (hits _ _)]
    apply runSquare
    · intro h x; unfold coin; unfold margin at hg; split <;> grind
    · intro h x; unfold coin; unfold margin at hg; split <;> split <;> grind
    · intro h x e; simp [sel] at e
      have a : i.val ≠ x.link.val := by omega
      simp [coin,edge,a]
    · intro h
      have t0 := l.2.2 h
      cases e : next h with
      | report => simp only [success,Rat.pow_zero]; split <;> grind
      | batch => rw [e] at t0; cases t0

theorem leafSq (γ : Rat) (hg : margin γ) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 1 t) :
    (success (coin .star i.succ γ) i.succ T [])^2 ≤
    (B γ)^(first i T)*success (coin .star 0 γ) i.succ T [] := leafSqAt γ hg i T t l []

theorem sumSuccess (p : Channel n) (hp : law p) (T : Plan n) (h : History n) :
    total (fun j => success p j T h) ≤ 1 := by
  induction T generalizing h with
  | report j =>
    simp only [success,eq_comm (a:=j)]
    rw [pick j (fun _ => 1)]; exact Rat.le_refl
  | batch xs next ih =>
    simp only [success]
    rw [runSum p (fun i u => success p i (next u) u)]
    exact runCap p hp _ _ (fun u => ih u u) xs h

theorem cutoff (γ x y : Rat) (k d : Nat) (hx : 0 ≤ x) (hy : y ≤ 1)
    (h : y^2 ≤ (B γ)^d*x) :
    ((k:Rat)+1)*y ≤ ((k:Rat)+1)*(1/4 + (B γ)^k*x) + d := by
  have u : 0 ≤ (k:Rat)+1 := by grind
  by_cases e : d ≤ k
  · have := Rat.mul_le_mul_of_nonneg_right (powMono _ (bOne γ) d k e) hx
    have := sq (y-1/2)
    have := Rat.mul_le_mul_of_nonneg_left (show y ≤ 1/4+(B γ)^k*x by grind) u
    grind
  · have := Rat.natCast_lt_natCast.mpr (show k < d by omega)
    have v := Rat.natCast_le_natCast.mpr (show k+1 ≤ d by omega)
    rw [Rat.natCast_add] at v
    have := Rat.mul_le_mul_of_nonneg_left hy u
    have := Rat.mul_nonneg u (show 0 ≤ 1/4+(B γ)^k*x by
      have := Rat.mul_nonneg (show 0 ≤ (B γ)^k by have := bPos γ k; grind) hx
      grind)
    grind

theorem leafAvg (γ : Rat) (hg : margin γ) (A : Strategy n) (w : accurate A .star γ)
    (t k : Nat) (l : ∀ j, legal true (A.plan j) 1 t) (i : Fin n) :
    ((k:Rat)+1)/2 ≤ (((k:Rat)+1)*(B γ)^k)*avg A (fun T => success (coin .star 0 γ) i.succ T []) +
      avg A (fun T => (first i T:Rat)) := by
  have h := avgMono A (fun T => ((k:Rat)+1)*success (coin .star i.succ γ) i.succ T [])
    (fun T => ((k:Rat)+1)*(1/4+(B γ)^k*success (coin .star 0 γ) i.succ T []) + (first i T:Rat))
    (fun j => cutoff γ _ _ k _ (good _ (admissible .star 0 hg).1 i.succ (A.plan j) []).1
      (good _ (admissible .star i.succ hg).1 i.succ (A.plan j) []).2 (leafSq γ hg i _ t (l j)))
  rw [avgScale,avgAdd,avgScale,avgAdd,avgConst,avgScale] at h
  have := Rat.mul_le_mul_of_nonneg_left (w i.succ _ (admissible .star i.succ hg)) (show 0 ≤ (k:Rat)+1 by grind)
  grind

theorem starExp (γ : Rat) (hg : margin γ) (hn : 0 < n) (t : Nat) (win : wins n .star γ true 1 t) :
    (n:Rat)/4 ≤ (B γ)^(4*t/n) := by
  let k := 4*t/n
  obtain ⟨A,l,w⟩ := win
  let p : Channel n := coin .star 0 γ
  have hp : law p := (admissible .star 0 hg).1
  have h := mono _ _ (leafAvg γ hg A w t k l)
  rw [const,add,scale,avgSum A (fun i T => success p i.succ T []),avgSum A (fun i T => (first i T:Rat))] at h
  have u := avgMono A (fun T => total (fun i => (first i T:Rat))) (fun _ => (t:Rat))
    (fun j => firstSum _ t (l j))
  have v := avgMono A (fun T => total (fun i : Fin n => success p i.succ T [])) (fun _ => 1)
    (fun j => by
      have a := sumSuccess p hp (A.plan j) []
      rw [split] at a
      have := (good p hp 0 (A.plan j) []).1
      grind)
  rw [avgConst] at u v
  have b := bPos γ k
  have e := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ ((k:Rat)+1)*(B γ)^k by
    exact Rat.mul_nonneg (by grind) (by grind))
  have c := Rat.natCast_lt_natCast.mpr (Nat.lt_mul_div_succ (4*t) hn)
  change ((4*t:Nat):Rat) < ((n*(k+1):Nat):Rat) at c
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add] at c
  change (n:Rat)/4 ≤ (B γ)^k
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_le_mul_of_nonneg_left (show (B γ)^k ≤ (n:Rat)/4 by grind) (show 0 ≤ (k:Rat)+1 by grind)
  grind
#print axioms starExp
theorem powLinear (i : Nat) (x : Rat) (hx : 0 ≤ x) (h : 2*i*x ≤ 1) :
    (1+x)^i ≤ 1+2*i*x := by
  induction i with
  | zero => simp [Rat.pow_zero]; grind
  | succ i ih =>
    rw [Rat.natCast_add] at h
    have a := ih (by grind)
    have v := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ 1+x by grind)
    have u := Rat.mul_le_mul_of_nonneg_right (show 2*i*x ≤ 1 by grind) hx
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

theorem monoPow (x y : Rat) (a : 0 ≤ x) (b : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    have u : 0 ≤ y^n := by
      by_cases h : 0 < y
      · have : 0 < y^n := Rat.pow_pos h
        grind
      have e : y = 0 := by grind
      subst y
      cases n <;> simp [Rat.pow_succ,Rat.pow_zero] <;> grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a) (Rat.mul_le_mul_of_nonneg_left b u)

theorem expProd (x : Rat) (n m : Nat) : x^(n*m) = (x^n)^m := by
  have add (i j : Nat) : x^(i+j) = x^i*x^j := by
    induction j with
    | zero => simp [Rat.pow_zero,Rat.mul_one]
    | succ j ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ x j]; grind
  induction m with
  | zero => simp [Rat.pow_zero]
  | succ m ih => rw [Nat.mul_succ,add,ih,Rat.pow_succ]

theorem bits (γ : Rat) (hg : margin γ) (k l : Nat) (h : (2:Rat)^l ≤ (B γ)^k) :
    (l:Rat) ≤ 2048*k*γ^2 := by
  have g := sq γ
  have z := Rat.mul_nonneg (show 0 ≤ (k:Rat) by grind) g
  have b := bOne γ
  by_cases big : 1 ≤ 512*γ^2
  · have y : B γ ≤ (2:Rat)^4 := by
      unfold margin at hg
      have := Rat.mul_nonneg (show 0 ≤ 1/4-γ by grind) (show 0 ≤ 1/4+γ by grind)
      unfold B
      rw [show (2:Rat)^4 = 16 by decide]
      grind
    have a := monoPow _ _ (show 0 ≤ B γ by grind) y k
    rw [← expProd] at a
    have lim : l ≤ 4*k := by
      apply Classical.byContradiction
      intro ne
      have u := powMono 2 (by decide) (4*k+1) l (by omega)
      rw [Rat.pow_succ] at u
      have v : 0 < (2:Rat)^(4*k) := Rat.pow_pos (by decide)
      grind
    have w := Rat.natCast_le_natCast.mpr lim
    rw [Rat.natCast_mul] at w
    have := Rat.mul_le_mul_of_nonneg_left big (show 0 ≤ (k:Rat) by grind)
    grind
  apply Classical.byContradiction
  intro ne
  have hl : 0 < l := by
    by_cases e : l = 0
    · subst l; grind
    omega
  let d := k/l+1
  have e := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self k l)
  rw [Rat.natCast_mul] at e
  have f := Rat.mul_le_mul_of_nonneg_right e g
  have small : 2*d*(128*γ^2) < 1 := by
    apply Classical.byContradiction
    intro no
    have a : 1 ≤ 2*d*(128*γ^2) := by grind
    unfold d at a
    rw [Rat.natCast_add] at a
    have := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ 512*(k/l:Nat)*γ^2 by grind)
      (show 0 ≤ (l:Rat) by grind)
    grind
  have w := powLinear d (128*γ^2) (by grind) (by grind)
  have s : (B γ)^d < 2 := by unfold B; grind
  have v := powMono _ b k (d*l) (by rw [Nat.mul_comm]; exact Nat.le_of_lt (Nat.lt_mul_div_succ k hl))
  rw [expProd] at v
  have strict (i : Nat) : ((B γ)^d)^(i+1) < (2:Rat)^(i+1) := by
    have q := bPos γ d
    have u := monoPow _ _ (show 0 ≤ (B γ)^d by grind) (show (B γ)^d ≤ 2 by grind) i
    have := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ (B γ)^d by grind)
    have := Rat.mul_lt_mul_of_pos_left s (show 0 < (2:Rat)^i from Rat.pow_pos (by decide))
    rw [Rat.pow_succ,Rat.pow_succ (2:Rat) i]
    grind
  have a := strict (l-1)
  rw [Nat.sub_add_cancel hl] at a
  grind

theorem logExp (γ : Rat) (hg : margin γ) (k n : Nat) (hn : 0 < n) (h : (n:Rat)/4 ≤ (B γ)^k) :
    (n.log2:Rat) ≤ 2 + 2048*k*γ^2 := by
  have a := Rat.natCast_le_natCast.mpr (Nat.log2_self_le (show n ≠ 0 by omega))
  rw [Rat.natCast_pow] at a
  by_cases e : 2 ≤ n.log2
  · let l := n.log2-2
    have r : n.log2 = l+2 := by unfold l; omega
    rw [r,Rat.natCast_add]
    rw [r,powAdd] at a
    have y : (2:Rat)^l*4 ≤ n := by
      change (2:Rat)^l*(2:Rat)^2 ≤ n at a
      rw [show (2:Rat)^2 = 4 by decide] at a
      exact a
    have := bits γ hg k l (by grind)
    grind
  have := Rat.natCast_lt_natCast.mpr (show n.log2 < 2 by omega)
  have := Rat.mul_nonneg (show 0 ≤ (k:Rat) by grind) (sq γ)
  grind
#print axioms logExp

theorem starOneLower (γ : Rat) (hg : margin γ) (hn : 0 < n) (t : Nat) (win : wins n .star γ true 1 t) :
    ((n*n.log2:Nat):Rat)/16384 ≤ γ^2*t := by
  have v := starLower γ hg 1 t win
  have u := logExp γ hg _ n hn (starExp γ hg hn t win)
  have := Rat.mul_le_mul_of_nonneg_left u (show 0 ≤ (n:Rat) by grind)
  have e := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (4*t) n)
  rw [Rat.natCast_mul,Rat.natCast_mul 4] at e
  have := Rat.mul_le_mul_of_nonneg_right e (sq γ)
  rw [Rat.natCast_mul]
  grind
#print axioms starOneLower

theorem anySq (γ : Rat) (hg : margin γ) (s : Shape) (a : Root n) (T : Plan n) (r t : Nat)
    (l : legal true T r t) (h : History n) :
    (success (coin s a γ) a T h)^2 ≤ (B γ)^t * success blind a T h := by
  induction T generalizing h r t with
  | report j =>
    have e := powMono _ (bOne γ) 0 t (by omega)
    rw [Rat.pow_zero] at e
    simp only [success]; split <;> grind
  | batch xs next ih =>
    cases r with
    | zero => cases l
    | succ r =>
      rw [legal] at l
      have len (ys : List (Query n)) : hits (fun _ => true) ys = ys.length := by
        induction ys <;> simp [hits, *]
      have e := runSquare (blind (n:=n)) (coin s a γ) (fun _ => true) γ
        (by intros; unfold blind; grind)
        (by intros; unfold blind coin; unfold margin at hg; split <;> grind)
        (by simp) (fun u => success blind a (next u) u)
        (fun u => success (coin s a γ) a (next u) u) (t-xs.length)
        (fun u => ih u r _ (l.2.2 u) u) xs h
      rw [len,Nat.sub_add_cancel l.1] at e
      exact e

theorem anyExp (γ : Rat) (hg : margin γ) (s : Shape) (r t : Nat) (win : wins n s γ true r t) :
    (n:Rat)/4 ≤ (B γ)^t := by
  obtain ⟨A,l,w⟩ := win
  have a : accurate A s γ := w
  have one (i : Root n) : 1/2 ≤ (B γ)^t*avg A (fun T => success blind i T []) := by
    have u := avgMono A (fun T => success (coin s i γ) i T [])
      (fun T => 1/4+(B γ)^t*success blind i T [])
      (fun j => by
        have := anySq γ hg s i (A.plan j) r t (l j) []
        have := sq (success (coin s i γ) i (A.plan j) []-1/2)
        grind)
    rw [avgAdd,avgConst,avgScale] at u
    have := a i _ (admissible s i hg)
    grind
  have b := mono _ _ one
  rw [const,scale,avgSum A (fun i T => success blind i T []),Rat.natCast_add] at b
  have v := avgMono A (fun T => total (fun i => success blind i T [])) (fun _ => 1)
    (fun j => sumSuccess blind (by intro h x; unfold blind; grind) (A.plan j) [])
  rw [avgConst] at v
  have := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ (B γ)^t by have := bPos γ t; grind)
  grind

theorem countCap (p : Channel n) (hp : law p) (i : Fin n) (T : Plan n) (r t : Nat)
    (l : legal true T r t) (h : History n) : count p i T h ≤ (t:Rat) := by
  induction T generalizing h r t with
  | report => rw [count]; grind
  | batch xs next ih =>
    cases r with
    | zero => cases l
    | succ r =>
      rw [legal] at l
      have a (ys : List (Query n)) : uses i ys ≤ (ys.length:Rat) := by
        induction ys with
        | nil => simp only [uses,List.length_nil]; grind
        | cons x ys hy => rw [uses,List.length_cons,Rat.natCast_add]; split <;> grind
      have u := a xs
      have v := runCap p hp (fun b => count p i (next b) b) ((t-xs.length:Nat):Rat)
        (fun b => ih b r _ (l.2.2 b) b) xs h
      have e := congrArg (fun a : Nat => (a:Rat)) (Nat.add_sub_of_le l.1)
      rw [Rat.natCast_add] at e
      rw [count]
      grind

theorem pathAnyLower (γ : Rat) (hg : margin γ) (hn : 0 < n) (r t : Nat)
    (win : wins n .path γ true r t) :
    (n.log2:Rat)/4096 ≤ γ^2*t := by
  have z := logExp γ hg t n hn (anyExp γ hg .path r t win)
  obtain ⟨A,l,w⟩ := win
  let i : Fin n := ⟨0,hn⟩
  have u := edgeBudget A .path γ hg w i i.castSucc i.succ
    (by intro e; have := congrArg Fin.val e; simp at this) (by
      intro j ne
      simp [edge]
      omega)
  have v := avgMono A (fun T => count (coin .path i.castSucc γ) i T []) (fun _ => (t:Rat))
    (fun j => countCap _ (admissible .path i.castSucc hg).1 i (A.plan j) r t (l j) [])
  rw [avgConst] at v
  have := Rat.mul_le_mul_of_nonneg_left v (sq γ)
  grind
#print axioms pathAnyLower
end Boundless.Curated.CS_H_CI_0107.Lower

namespace Boundless.Curated.CS_H_CI_0107.Lower
variable {n d : Nat}

/-- Charge for changing just the first batch to a common reference root. -/
def bill (P : Query n → Bool) : List (Query n) → Rat
  | [] => 0
  | x::xs => (if P x then 1 else 0) + bill P xs

theorem transfer (p q : Channel n) (P : Query n → Bool) (γ : Rat)
    (hp : ∀ h x, 1/4 ≤ p h x ∧ p h x ≤ 3/4) (hq : law q)
    (hd : ∀ h x, -2*γ ≤ q h x-p h x ∧ q h x-p h x ≤ 2*γ)
    (same : ∀ h x, P x = false → p h x = q h x)
    (g : History n → Rat) (hg : ∀ h, 0 ≤ g h ∧ g h ≤ 1)
    (xs : List (Query n)) (h : History n) :
    (runBatch q g xs h)^2 ≤ runBatch p (fun u => (g u)^2) xs h + 32*γ^2*bill P xs := by
  induction xs generalizing h with
  | nil => simp only [bill,runBatch]; grind
  | cons x xs ih =>
    let a := (x,true)::h
    let b := (x,false)::h
    have t := hp h x
    have l := Rat.mul_le_mul_of_nonneg_left (ih a) (show 0 ≤ p h x by grind)
    have r := Rat.mul_le_mul_of_nonneg_left (ih b) (show 0 ≤ 1-p h x by grind)
    have u := runUnit q hq g hg xs a
    have v := runUnit q hq g hg xs b
    have step : (runBatch q g (x::xs) h)^2 ≤
        p h x*(runBatch q g xs a)^2 + (1-p h x)*(runBatch q g xs b)^2 +
          32*γ^2*(if P x then 1 else 0) := by
      cases eq : P x with
      | true =>
        simp only [ite_true,Rat.mul_one]
        exact squareStep _ _ _ _ _ t (hq h x) (hd h x) u v
      | false =>
        have w := squareStep _ _ _ _ 0 t (hq h x) (by rw [same h x eq]; grind) u v
        change (q h x*runBatch q g xs a+(1-q h x)*runBatch q g xs b)^2 ≤ _
        simp only [Bool.false_eq_true,ite_false]; grind
    simp only [runBatch,bill] at step ⊢
    simp only [a,b] at l r step
    grind

theorem billSum (P : Fin d → Query n → Bool)
    (un : ∀ x i j, P i x = true → P j x = true → i = j) (xs : List (Query n)) :
    total (fun i => bill (P i) xs) ≤ (xs.length:Rat) := by
  induction xs with
  | nil => simp [bill,const]
  | cons x xs ih =>
    simp only [bill,add,List.length_cons,Rat.natCast_add]
    have one : total (fun i => if P i x then 1 else 0) ≤ 1 := by
      by_cases e : ∃ j, P j x = true
      · obtain ⟨j,a⟩ := e
        have w := mono (fun i => if P i x then 1 else 0)
          (fun i => if i = j then 1 else 0) (fun i => by
            by_cases h : P i x = true
            · rw [ite_eq_left h,ite_eq_left (un x i j h a)]; exact Rat.le_refl
            · rw [ite_eq_right h]; split <;> grind)
        rw [pick j (fun _ => 1)] at w
        exact w
      have w : ∀ i, P i x ≠ true := fun i h => e ⟨i,h⟩
      simp only [ite_eq_right (w _),const]; grind
    grind

theorem runPair (p : Channel n) (hp : law p) (f g c : History n → Rat) (a : Rat)
    (h : ∀ u, f u + g u ≤ 1 + a*c u) (xs : List (Query n)) (u : History n) :
    runBatch p f xs u + runBatch p g xs u ≤ 1+a*runBatch p c xs u := by
  induction xs generalizing u with
  | nil => exact h u
  | cons x xs ih =>
    have t := hp u x
    have := Rat.mul_le_mul_of_nonneg_left (ih ((x,true)::u)) t.1
    have := Rat.mul_le_mul_of_nonneg_left (ih ((x,false)::u)) (show 0 ≤ 1-p u x by grind)
    simp only [runBatch]; grind

def initial (P : Query n → Bool) : Plan n → Rat
  | .report _ => 0
  | .batch xs _ => bill P xs

theorem shortCount (p : Channel n) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 1 t) (h : History n) : count p i T h = initial (sel i) T := by
  cases T with
  | report => rfl
  | batch xs next =>
    rw [legal] at l
    have z : (fun u => count p i (next u) u) = fun _ => 0 :=
      funext fun u => noContinuation p i _ _ (l.2.2 u) u
    have a (ys : List (Query n)) (u : History n) : runBatch p (fun _ => 0) ys u = 0 := by
      induction ys generalizing u with
      | nil => rfl
      | cons y ys ih => rw [runBatch,ih,ih]; grind
    have b (ys : List (Query n)) : uses i ys = bill (sel i) ys := by
      induction ys <;> simp [uses,bill,sel, *]
    rw [count,z,a,b,initial,Rat.add_zero]

def later (p : Channel n) (i : Fin n) : Plan n → Rat
  | .report _ => 0
  | .batch xs next => runBatch p (fun u => initial (sel i) (next u)) xs []

theorem initialSum (P : Fin d → Query n → Bool)
    (un : ∀ x i j, P i x = true → P j x = true → i = j)
    (T : Plan n) (r t : Nat) (l : legal true T r t) :
    total (fun i => initial (P i) T) ≤ (t:Rat) := by
  cases T with
  | report => simp only [initial,const]; grind
  | batch xs next =>
    cases r with
    | zero => cases l
    | succ r =>
      rw [legal] at l
      exact Rat.le_trans (billSum P un xs) (Rat.natCast_le_natCast.mpr l.1)

theorem laterSum (p : Channel n) (hp : law p) (a : Fin d → Fin n)
    (inj : ∀ i j, a i = a j → i = j) (T : Plan n) (t : Nat) (l : legal true T 2 t) :
    total (fun i => later p (a i) T) ≤ (t:Rat) := by
  cases T with
  | report => simp only [later,const]; grind
  | batch xs next =>
    rw [legal] at l
    simp only [later]
    rw [runSum p (fun i u => initial (sel (a i)) (next u))]
    apply runCap p hp
    intro u
    apply Rat.le_trans (initialSum (fun i => sel (a i)) _ _ _ _ (l.2.2 u))
    · exact Rat.natCast_le_natCast.mpr (Nat.sub_le _ _)
    · intro x i j e f; simp [sel] at e f; exact inj i j (e.trans f.symm)
#print axioms laterSum

def rate (γ : Rat) (a : Root n) (T : Plan n) := success (coin .path a γ) a T []

theorem pathSwitch (γ : Rat) (hg : margin γ) (a c : Root n) (P : Query n → Bool)
    (same : ∀ x, P x = false → edge .path c x.link = edge .path a x.link)
    (xs : List (Query n)) (next : History n → Plan n) :
    (rate γ a (.batch xs next))^2 ≤
    runBatch (coin .path c γ) (fun u => (success (coin .path a γ) a (next u) u)^2) xs [] +
      32*γ^2*bill P xs := by
  unfold rate; rw [success]
  apply transfer
  · intro h x; unfold coin; unfold margin at hg; split <;> grind
  · exact (admissible .path a hg).1
  · intro h x; unfold coin; unfold margin at hg; split <;> split <;> grind
  · intro h x e; unfold coin; rw [same x e]
  · intro u; exact good _ (admissible .path a hg).1 a (next u) u

theorem blockPair (γ : Rat) (hg : margin γ) (i : Fin n) (c : Root n) (P : Query n → Bool)
    (left : ∀ x, P x = false → edge .path c x.link = edge .path i.castSucc x.link)
    (right : ∀ x, P x = false → edge .path c x.link = edge .path i.succ x.link)
    (T : Plan n) (t : Nat) (l : legal true T 2 t) :
    (rate γ i.castSucc T)^2 + (rate γ i.succ T)^2 ≤
      1 + 64*γ^2*initial P T + 32*γ^2*later (coin .path c γ) i T := by
  have ne : i.castSucc ≠ i.succ := by intro e; have := congrArg Fin.val e; simp at this
  cases T with
  | report j => simp only [rate,initial,later,success]; split <;> split <;> grind
  | batch xs next =>
    rw [legal] at l
    have a := pathSwitch γ hg _ c P left xs next
    have b := pathSwitch γ hg _ c P right xs next
    have u := runPair _ (admissible .path c hg).1
      (fun h => (success (coin .path i.castSucc γ) i.castSucc (next h) h)^2)
      (fun h => (success (coin .path i.succ γ) i.succ (next h) h)^2)
      (fun h => initial (sel i) (next h)) (32*γ^2) (fun h => by
        have z := pairCharge .path i.castSucc i.succ i γ hg ne
          (by intro j e; simp [edge]; omega) (next h) h
        rw [shortCount _ _ _ _ (l.2.2 h)] at z
        have y := good _ (admissible .path i.castSucc hg).1 i.castSucc (next h) h
        have := Rat.mul_nonneg y.1 (show 0 ≤ 1-success (coin .path i.castSucc γ) i.castSucc (next h) h by grind)
        grind) xs []
    rw [initial,later]
    grind

theorem blockBudget (γ : Rat) (hg : margin γ) (i : Fin n) (c : Root n) (P : Query n → Bool)
    (left : ∀ x, P x = false → edge .path c x.link = edge .path i.castSucc x.link)
    (right : ∀ x, P x = false → edge .path c x.link = edge .path i.succ x.link)
    (A : Strategy n) (t : Nat) (l : ∀ j, legal true (A.plan j) 2 t) (win : accurate A .path γ) :
    1/8 ≤ 64*γ^2*avg A (initial P) + 32*γ^2*avg A (later (coin .path c γ) i) := by
  have v := avgMono A (fun T => (3/2)*(rate γ i.castSucc T + rate γ i.succ T))
    (fun T => 17/8 + 64*γ^2*initial P T + 32*γ^2*later (coin .path c γ) i T)
    (fun j => by
      have := blockPair γ hg i c P left right _ t (l j)
      have := sq (rate γ i.castSucc (A.plan j) - 3/4)
      have := sq (rate γ i.succ (A.plan j) - 3/4)
      grind)
  rw [avgScale,avgAdd,avgAdd,avgAdd,avgConst,avgScale,avgScale] at v
  have u : 3/4 ≤ avg A (rate γ i.castSucc) := win _ _ (admissible .path i.castSucc hg)
  have w : 3/4 ≤ avg A (rate γ i.succ) := win _ _ (admissible .path i.succ hg)
  grind

def zone (j : Fin d) (x : Query n) := decide (j.val*d ≤ x.link.val ∧ x.link.val < j.val*d+d)

theorem pathBlock (γ : Rat) (hg : margin γ) (h : d^2 ≤ n) (j : Fin d)
    (A : Strategy n) (t : Nat) (l : ∀ i, legal true (A.plan i) 2 t) (win : accurate A .path γ) :
    (d:Rat)/8 ≤ (d* (64*γ^2))*avg A (initial (zone j)) + 32*γ^2*t := by
  have lim : j.val*d+d ≤ n := by
    rw [← Nat.succ_mul]
    rw [Nat.pow_two] at h
    exact Nat.le_trans (Nat.mul_le_mul_right d j.isLt) h
  let c : Root n := ⟨j.val*d,by omega⟩
  let a : Fin d → Fin n := fun i => ⟨j.val*d+i.val,by omega⟩
  have f (i : Fin d) : 1/8 ≤ 64*γ^2*avg A (initial (zone j)) +
      32*γ^2*avg A (later (coin .path c γ) (a i)) := by
    apply blockBudget γ hg (a i) c (zone j) _ _ A t l win
    all_goals intro x e; simp [zone] at e; simp [edge,a,c]; omega
  have s := mono _ _ f
  rw [const,add,const,scale,avgSum A (fun i => later (coin .path c γ) (a i))] at s
  have inj : ∀ i j, a i = a j → i = j := by intro i j e; simp [a] at e; omega
  have v := avgMono A (fun T => total (fun i => later (coin .path c γ) (a i) T)) (fun _ => (t:Rat))
    (fun m => laterSum _ (admissible .path c hg).1 a inj _ _ (l m))
  rw [avgConst] at v
  have := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ 32*γ^2 by have := sq γ; grind)
  grind

theorem pathTwoLower (γ : Rat) (hg : margin γ) (h : d^2 ≤ n) (t : Nat)
    (win : wins n .path γ true 2 t) : (d:Rat)/768 ≤ γ^2*t := by
  obtain ⟨A,l,w⟩ := win
  have z := mono _ _ (fun j : Fin d => pathBlock γ hg h j A t l w)
  rw [const,add,scale,avgSum A (fun j => initial (zone j)),const] at z
  have un (x : Query n) (i j : Fin d) (u : zone i x = true) (v : zone j x = true) : i = j := by
    simp [zone] at u v
    have le (a b : Fin d) (e : a.val < b.val) : a.val*d+d ≤ b.val*d := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d e
    by_cases e : i.val < j.val
    · have := le i j e; omega
    by_cases f : j.val < i.val
    · have := le j i f; omega
    omega
  have v := avgMono A (fun T => total (fun j : Fin d => initial (zone j) T)) (fun _ => (t:Rat))
    (fun m => initialSum zone un _ _ _ (l m))
  rw [avgConst] at v
  have u := Rat.mul_nonneg (show 0 ≤ (d:Rat) by grind) (sq γ)
  have := Rat.mul_le_mul_of_nonneg_left v u
  have y := Rat.mul_nonneg (sq γ) (show 0 ≤ (t:Rat) by grind)
  by_cases e : d = 0
  · subst d; grind
  have a := Rat.natCast_lt_natCast.mpr (show 0 < d by omega)
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_lt_mul_of_pos_left (show γ^2*t < (d:Rat)/768 by grind) (show 0 < (d:Rat) by grind)
  grind
#print axioms pathTwoLower

/-- A first-stage cutoff and a separate, larger confirmation cutoff. -/
theorem initialEq (i : Fin n) (T : Plan n) : initial (sel i) T = (first i T:Rat) := by
  cases T with
  | report => simp [initial,first]
  | batch xs next =>
    rw [initial,first]
    induction xs with
    | nil => simp [hits,bill]
    | cons x xs ih => rw [hits,bill,Rat.natCast_add,ih]; split <;> grind

theorem runLin (p : Channel n) (f g : History n → Rat) (a b : Rat)
    (xs : List (Query n)) (h : History n) :
    runBatch p (fun u => a*f u+b*g u) xs h = a*runBatch p f xs h+b*runBatch p g xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => simp only [runBatch,ih]; grind

theorem confirm (γ : Rat) (hg : margin γ) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 1 t) (u : History n) (m : Nat) (z : Rat) (hz : 0 < z) (e : z*m = 1) :
    (success (coin .star i.succ γ) i.succ T u)^2 ≤
    (B γ)^m * success (coin .star 0 γ) i.succ T u + z * initial (sel i) T := by
  rw [initialEq]
  have a := good _ (admissible .star 0 hg).1 i.succ T u
  have v := Rat.mul_nonneg (show 0 ≤ z by grind) (show 0 ≤ (first i T:Rat) by grind)
  by_cases h : first i T ≤ m
  · have := leafSqAt γ hg i T t l u
    have := Rat.mul_le_mul_of_nonneg_right (powMono _ (bOne γ) _ _ h) a.1
    grind
  have b := good _ (admissible .star i.succ hg).1 i.succ T u
  have := Rat.mul_le_mul_of_nonneg_left b.2 b.1
  have := Rat.mul_nonneg (show 0 ≤ (B γ)^m by have := bPos γ m; grind) a.1
  have := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (show m ≤ first i T by omega))
    (show 0 ≤ z by grind)
  grind

def center (γ : Rat) (i : Fin n) (T : Plan n) := success (coin .star 0 γ) i.succ T []
def leaf (γ : Rat) (i : Fin n) (T : Plan n) := success (coin .star i.succ γ) i.succ T []

theorem twiceSq (γ : Rat) (hg : margin γ) (i : Fin n) (T : Plan n) (t : Nat)
    (l : legal true T 2 t) (m : Nat) (z : Rat) (hz : 0 < z) (e : z*m = 1) :
    (leaf γ i T)^2 ≤ (B γ)^(first i T) *
      ((B γ)^m*center γ i T + z*later (coin .star 0 γ) i T) := by
  cases T with
  | report j =>
    have a := powMono _ (bOne γ) 0 m (by omega)
    rw [Rat.pow_zero] at a
    simp only [leaf,center,first,later,success,Rat.pow_zero]; split <;> grind
  | batch xs next =>
    rw [legal] at l
    have w := runSquare (coin .star 0 γ) (coin .star i.succ γ) (sel i) γ
      (by intro h x; unfold coin; unfold margin at hg; split <;> grind)
      (by intro h x; unfold coin; unfold margin at hg; split <;> split <;> grind)
      (by intro h x u; simp [sel] at u
          have a : i.val ≠ x.link.val := by omega
          simp [coin,edge,a])
      (fun u => (B γ)^m*success (coin .star 0 γ) i.succ (next u) u + z*initial (sel i) (next u))
      (fun u => success (coin .star i.succ γ) i.succ (next u) u)
      0 (fun u => by rw [Rat.pow_zero,Rat.one_mul]; exact confirm γ hg i _ _ (l.2.2 u) u m z hz e)
      xs []
    rw [Nat.zero_add,runLin] at w
    exact w

theorem twiceAvg (γ : Rat) (hg : margin γ) (i : Fin n) (A : Strategy n) (t : Nat)
    (l : ∀ j, legal true (A.plan j) 2 t) (w : accurate A .star γ)
    (k m : Nat) (z : Rat) (hz : 0 < z) (e : z*m = 1) :
    ((k:Rat)+1)/2 ≤ (((k:Rat)+1)*(B γ)^k) *
      ((B γ)^m*avg A (center γ i) + z*avg A (later (coin .star 0 γ) i)) + avg A (initial (sel i)) := by
  have u := avgMono A (fun T => ((k:Rat)+1)*leaf γ i T)
    (fun T => ((k:Rat)+1)*(1/4+(B γ)^k*((B γ)^m*center γ i T + z*later (coin .star 0 γ) i T)) +
      initial (sel i) T)
    (fun j => by
      rw [initialEq]
      have h := twiceSq γ hg i (A.plan j) t (l j) m z hz e
      apply cutoff γ _ _ k _ _ (good _ (admissible .star i.succ hg).1 i.succ (A.plan j) []).2 h
      have a := bPos γ (first i (A.plan j))
      have := sq (leaf γ i (A.plan j))
      apply Classical.byContradiction
      intro ne
      have b := Rat.mul_lt_mul_of_pos_left
        (show (B γ)^m*center γ i (A.plan j) + z*later (coin .star 0 γ) i (A.plan j) < 0 by grind) a
      grind)
  rw [avgScale,avgAdd,avgScale,avgAdd,avgConst,avgScale,avgAdd,avgScale,avgScale] at u
  have a : 3/4 ≤ avg A (leaf γ i) := w _ _ (admissible .star i.succ hg)
  have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ (k:Rat)+1 by grind)
  grind
#print axioms twiceAvg

theorem twiceExp (γ : Rat) (hg : margin γ) (hn : 0 < n) (t : Nat)
    (win : wins n .star γ true 2 t) (m : Nat)
    (large : ((8*t/n:Nat)+1:Rat)*(B γ)^(8*t/n) ≤ m) :
    (n:Rat)/4 ≤ (B γ)^(8*t/n+m) := by
  let k := 8*t/n
  let K : Rat := (k:Rat)+1
  have kp : 0 < K := by unfold K; grind
  have pos := Rat.mul_pos kp (bPos γ k)
  change K*(B γ)^k ≤ m at large
  have mp : 0 < (m:Rat) := by grind
  let z := (m:Rat)⁻¹
  have hz : 0 < z := Rat.inv_pos.mpr mp
  have e : z*m = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel _ (by grind)
  obtain ⟨A,l,w⟩ := win
  let p : Channel n := coin .star 0 γ
  have hp : law p := (admissible .star 0 hg).1
  have h := mono _ _ (fun i => twiceAvg γ hg i A t l w k m z hz e)
  rw [const,add,scale,add,scale,scale,avgSum A (center γ),avgSum A (later p),
    avgSum A (fun i => initial (sel i))] at h
  have u := avgMono A (fun T => total (fun i => initial (sel i) T)) (fun _ => (t:Rat))
    (fun j => initialSum sel (by intro x i r a b; simp [sel] at a b; exact a.trans b.symm) _ _ _ (l j))
  have v := avgMono A (fun T => total (fun i => later p i T)) (fun _ => (t:Rat))
    (fun j => laterSum p hp (fun i => i) (fun _ _ e => e) _ _ (l j))
  have a := avgMono A (fun T => total (fun i => center γ i T)) (fun _ => 1)
    (fun j => by
      have y := sumSuccess p hp (A.plan j) []
      rw [split] at y
      have := (good p hp 0 (A.plan j) []).1
      unfold center p at *
      grind)
  rw [avgConst] at u v a
  have x := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ K*(B γ)^k*(B γ)^m
    by have := Rat.mul_pos pos (bPos γ m); grind)
  have y := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ K*(B γ)^k*z
    by have := Rat.mul_pos pos hz; grind)
  have b := Rat.mul_le_mul_of_nonneg_right large (show 0 ≤ z by grind)
  have r := Rat.mul_le_mul_of_nonneg_right (show K*(B γ)^k*z ≤ 1 by grind) (show 0 ≤ (t:Rat) by grind)
  have c := Rat.natCast_lt_natCast.mpr (Nat.lt_mul_div_succ (8*t) hn)
  change ((8*t:Nat):Rat) < ((n*(k+1):Nat):Rat) at c
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add] at c
  change (n:Rat)/4 ≤ (B γ)^(k+m)
  rw [powAdd]
  apply Classical.byContradiction
  intro ne
  have := Rat.mul_le_mul_of_nonneg_left (show (B γ)^k*(B γ)^m ≤ (n:Rat)/4 by grind) (show 0 ≤ K by grind)
  unfold K at *
  grind
#print axioms twiceExp

theorem dyadicCover (γ : Rat) (hg : margin γ) (k : Nat) :
    ∃ j : Nat, (B γ)^k ≤ (2:Rat)^j ∧ (j:Rat) ≤ 1 + 2048*k*γ^2 := by
  have a : B γ ≤ (2:Rat)^4 := by
    unfold margin at hg
    have := Rat.mul_nonneg (show 0 ≤ 1/4-γ by grind) (show 0 ≤ 1/4+γ by grind)
    unfold B
    rw [show (2:Rat)^4 = 16 by decide]
    grind
  have b := monoPow _ _ (show 0 ≤ B γ by have := bOne γ; grind) a k
  rw [← expProd] at b
  suffices ∀ m : Nat, (B γ)^k ≤ (2:Rat)^m →
      ∃ j : Nat, (B γ)^k ≤ (2:Rat)^j ∧ (j:Rat) ≤ 1 + 2048*k*γ^2 from this _ b
  intro m
  induction m with
  | zero =>
    intro h
    have := Rat.mul_nonneg (show 0 ≤ (k:Rat) by grind) (sq γ)
    exact ⟨0,h,by grind⟩
  | succ m ih =>
    intro h
    by_cases e : (B γ)^k ≤ (2:Rat)^m
    · exact ih e
    have := bits γ hg k m (by grind)
    exact ⟨m+1,h,by rw [Rat.natCast_add]; grind⟩

theorem bern (γ : Rat) (k : Nat) :
    1 + 128*k*γ^2 ≤ (B γ)^k := by
  induction k with
  | zero => rw [Rat.pow_zero]; grind
  | succ k ih =>
    have u := sq γ
    have v := Rat.mul_nonneg (show 0 ≤ (k:Rat) by grind) u
    have := Rat.mul_nonneg v u
    have b := bOne γ
    have r := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ B γ by grind)
    rw [Rat.pow_succ (B γ) k,Rat.natCast_add]
    unfold B at *
    grind

theorem doubleBits (γ : Rat) (hg : margin γ) (k j : Nat)
    (a : (B γ)^k ≤ (2:Rat)^j)
    (h : (n.log2:Rat) ≤ 2 + 2048*((k+(k+1)*2^j:Nat):Rat)*γ^2) :
    n.log2.log2 ≤ 13 + (j+j) := by
  have u := bern γ k
  have b := sq γ
  have c := Rat.mul_nonneg (show 0 ≤ (k:Rat) by grind) b
  have g : γ^2 ≤ 1 := by
    unfold margin at hg
    have := Rat.mul_nonneg (show 0 ≤ 1-γ by grind) (show 0 ≤ 1+γ by grind)
    grind
  have w : 1 ≤ (2:Rat)^j := by grind
  have f := Rat.mul_le_mul_of_nonneg_right (show ((k:Rat)+1)*γ^2 ≤ 2*(2:Rat)^j by grind)
    (show 0 ≤ (2:Rat)^j by grind)
  have r := Rat.mul_le_mul_of_nonneg_left w (show 0 ≤ (2:Rat)^j by grind)
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_pow,Rat.natCast_ofNat] at h
  have e : n.log2 ≤ 2^(13+(j+j)) := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_pow,Rat.natCast_ofNat,powAdd,powAdd (2:Rat) j j,show (2:Rat)^13 = 8192 by decide]
    grind
  by_cases z : n.log2 = 0
  · rw [z,show (0:Nat).log2 = 0 by decide]; omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans (Nat.log2_self_le z) e)

theorem starTwoLower (γ : Rat) (hg : margin γ) (hn : 0 < n) (t : Nat)
    (win : wins n .star γ true 2 t) : ((n*(1+n.log2.log2):Nat):Rat)/65536 ≤ γ^2*t := by
  let k := 8*t/n
  obtain ⟨j,a,b⟩ := dyadicCover γ hg k
  have y : ((k:Rat)+1)*(B γ)^k ≤ (((k+1)*2^j:Nat):Rat) := by
    rw [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_pow,Rat.natCast_ofNat]
    have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ (k:Rat)+1 by grind)
    grind
  have h := logExp γ hg _ n hn (twiceExp γ hg hn t win _ y)
  have e := Rat.natCast_le_natCast.mpr (doubleBits γ hg k j a h)
  rw [Rat.natCast_add,Rat.natCast_add] at e
  have z := Rat.mul_le_mul_of_nonneg_left (show (n.log2.log2:Rat) ≤ 15+4096*k*γ^2 by grind)
    (show 0 ≤ (n:Rat) by grind)
  have q := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (8*t) n)
  rw [Rat.natCast_mul,Rat.natCast_mul 8] at q
  have := Rat.mul_le_mul_of_nonneg_right q (sq γ)
  have := starLower γ hg 2 t win
  rw [Rat.natCast_mul,Rat.natCast_add]
  unfold k at z
  grind
#print axioms starTwoLower

/-- Only the constructive strategies are needed for the remaining direction. -/
def attainable (n : Nat) (s : Shape) (γ C : Rat) (rounds : Nat → Nat) (size : Nat) :=
  ∃ t, wins n s γ true (rounds t) t ∧ γ^2*t ≤ C*size

def upperFamily (C : Rat) : Prop :=
  ∀ (n : Nat) (γ : Rat), 4 ≤ n → 0 < γ → γ ≤ 1/4 →
    attainable n .path γ C (fun _ => 1) n ∧
    (∀ d : Nat, d^2 ≤ n → n < (d+1)^2 → attainable n .path γ C (fun _ => 2) d) ∧
    attainable n .path γ C id n.log2 ∧
    attainable n .star γ C (fun _ => 1) (n*n.log2) ∧
    attainable n .star γ C (fun _ => 2) (n*(1+n.log2.log2)) ∧
    attainable n .star γ C id n

theorem least (P : Nat → Prop) (a : Nat) (h : P a) :
    ∃ t, P t ∧ ∀ b, P b → t ≤ b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases e : ∃ b, b < a ∧ P b
    · obtain ⟨b,hb,pb⟩ := e
      exact ih b hb pb
    exact ⟨a,h,fun b hb => by
      by_cases r : b < a
      · exact False.elim (e ⟨b,r,hb⟩)
      omega⟩

theorem matchRate {s : Shape} {γ C : Rat} {r : Nat → Nat} {size : Nat}
    (att : attainable n s γ C r size)
    (lb : ∀ t, wins n s γ true (r t) t → (1/65536)*size ≤ γ^2*t) :
    ∃ t, wins n s γ true (r t) t ∧ (∀ b, wins n s γ true (r b) b → t ≤ b) ∧
    (1/65536)*size ≤ γ^2*t ∧ γ^2*t ≤ C*size := by
  obtain ⟨a,wa,ua⟩ := att
  obtain ⟨t,wt,mt⟩ := least (fun b => wins n s γ true (r b) b) a wa
  exact ⟨t,wt,mt,lb t wt,Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (mt a wa)) (sq γ)) ua⟩

theorem sufficient (C : Rat) (big : 1/65536 ≤ C) (up : upperFamily C) : OpenProblem := by
  refine ⟨1/65536,C,by grind,big,?_⟩
  intro n γ hn hp hs
  have hg : margin γ := ⟨hp,hs⟩
  have n0 : 0 < n := by omega
  obtain ⟨a,b,c,d,e,f⟩ := up n γ hn hp hs
  refine ⟨fun s => oneOrder s γ hs hn,matchRate a ?_,?_,matchRate c ?_,matchRate d ?_,
    matchRate e ?_,matchRate f ?_,pathCost n,starCost hn⟩
  · intro t w; have := pathLower γ hg t w; grind
  · intro m h k; apply matchRate (b m h k)
    intro t w; have := pathTwoLower γ hg h t w; grind
  · intro t w; have := pathAnyLower γ hg n0 t t w; grind
  · intro t w
    have weaken (m : Nat) (v : (m:Rat)/16384 ≤ γ^2*t) : (1/65536)*(m:Rat) ≤ γ^2*t := by grind
    exact weaken _ (starOneLower γ hg n0 t w)
  · intro t w; have := starTwoLower γ hg n0 t w; grind
  · intro t w; have := starLower γ hg t t w; grind
#print axioms sufficient
end Boundless.Curated.CS_H_CI_0107.Lower
