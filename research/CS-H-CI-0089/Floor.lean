import Init

/-!
CS-H-CI-0089, C11. Joint rates for paired text interventions with two validation designs.
Bin Huang (@benny108), assisted by OpenAI Codex. Source and conventions in README.md.
-/
namespace Boundless.Curated.CS_H_CI_0089

def unitRange (x : Rat) : Prop := 0 ≤ x ∧ x ≤ 1
def dist (x y : Rat) : Rat := if x ≤ y then y-x else x-y
def total {n : Nat} (f : Fin n → Rat) := ((List.finRange n).map f).sum

/-- Two text interventions per context. g estimates the manipulated feature,
h estimates the common background. The annotator scores both rendered arms. -/
structure Panel (n : Nat) where
  text : Fin n → Bool → String
  g : String → Rat
  h : String → Rat
  label : Fin n → Bool → Rat

structure World (n : Nat) extends Panel n where
  feature : String → Rat
  background : String → Rat
  response : Fin n → Rat → Rat → Rat

variable {n : Nat}
def gold (w : World n) (i : Fin n) (t : Bool) :=
  w.response i (w.feature (w.text i t)) (w.background (w.text i false))

def rendered (w : World n) (i : Fin n) (t : Bool) :=
  w.response i (w.g (w.text i t)) (w.h (w.text i false))

def effect (w : World n) :=
  total (fun i => gold w i true - gold w i false) / (n : Rat)

/-- Budgets are total absolute errors per arm. No independence of the
representation and annotation errors is imposed. -/
def admissible (w : World n) (G H A : Nat) : Prop :=
  (∀ i x y, unitRange x → unitRange y → unitRange (w.response i x y)) ∧
  (∀ i x y u v, unitRange x → unitRange y → unitRange u → unitRange v →
    dist (w.response i x y) (w.response i u v) ≤ dist x u + dist y v) ∧
  (∀ i, w.text i false ≠ w.text i true ∧
    w.background (w.text i false) = w.background (w.text i true) ∧
    w.h (w.text i false) = w.h (w.text i true)) ∧
  (∀ i t, unitRange (w.feature (w.text i t)) ∧ unitRange (w.g (w.text i t)) ∧
    unitRange (w.background (w.text i t)) ∧ unitRange (w.h (w.text i t)) ∧
    unitRange (w.label i t)) ∧
  (∀ t, total (fun i => dist (w.feature (w.text i t)) (w.g (w.text i t))) ≤ (G : Rat)) ∧
  total (fun i => dist (w.background (w.text i false)) (w.h (w.text i false))) ≤ (H : Rat) ∧
  (∀ t, total (fun i => dist (rendered w i t) (w.label i t)) ≤ (A : Rat))

inductive Design where
  | annotation
  | joint

structure Reply where
  checked : Bool → Rat
  validation : Option ((Bool → Rat) × Rat × (Bool → Rat))

def answer (w : World n) (d : Design) (i : Fin n) : Reply :=
  ⟨rendered w i, match d with
    | .annotation => none
    | .joint => some (fun t => w.feature (w.text i t), w.background (w.text i false), gold w i)⟩

/-- A policy may stop early or choose another context after seeing the reply. -/
inductive Plan (n : Nat) : Nat → Type where
  | stop {m : Nat} : Rat → Plan n m
  | ask {m : Nat} : Fin n → (Reply → Plan n m) → Plan n (m+1)

def run (w : World n) (d : Design) : {m : Nat} → Plan n m → Rat
  | _, .stop y => y
  | _, .ask i next => run w d (next (answer w d i))

/-- A uniform finite seed with arbitrary positive support, independent of the world. -/
structure Estimator (n m : Nat) where
  seeds : Nat
  positive : 0 < seeds
  choose : Panel n → Fin seeds → Plan n m

def risk {m : Nat} (d : Design) (e : Estimator n m) (w : World n) :=
  total (fun j => (run w d (e.choose w.toPanel j) - effect w)^2) / (e.seeds : Rat)

def auditRate (n m b : Nat) : Rat :=
  ((b : Rat)/n)^2 * (1 - (m : Rat)/n) / (1 + (m : Rat)*b/n)

def matchesRate (n m G H A : Nat) (d : Design) (r c C : Rat) : Prop :=
  (∃ e : Estimator n m, ∀ w : World n, admissible w G H A → risk d e w ≤ C*r) ∧
  (∀ e : Estimator n m, ∃ w : World n, admissible w G H A ∧ c*r ≤ risk d e w)

/-- Uniform constants for both validation designs, including zero error,
no validation and complete validation. -/
def OpenProblem : Prop :=
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
  ∀ n m G H A : Nat, 2 ≤ n → m ≤ n → G+H+A ≤ n →
    matchesRate n m G H A .joint (auditRate n m (G+H+A)) c C ∧
    matchesRate n m G H A .annotation
      ((((G : Rat)+H)/n)^2 + auditRate n m A) c C

end Boundless.Curated.CS_H_CI_0089

namespace Boundless.Curated.CS_H_CI_0089
variable {n m : Nat}

theorem constant (n : Nat) (x : Rat) :
    total (fun _ : Fin n => x) = (n : Rat)*x := by
  have aux (l : List (Fin n)) : (l.map (fun _ => x)).sum = (l.length : Rat)*x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,ih]
      simp
      grind
  unfold total
  rw [aux,List.length_finRange]

def surface (x y : Rat) := if x+y ≤ 1 then 0 else x+y-1

def witness (n : Nat) (g h : Rat) (active : Bool) : World n where
  text _ t := if t then "edit" else "base"
  g s := if s="edit" then 1-g else 0
  h _ := g
  label _ _ := 0
  feature s := if s="edit" then (if active then 1 else 1-g) else 0
  background _ := if active then g+h else g
  response _ := surface

theorem obsZero (g h : Rat) (b : Bool) (i : Fin n) (t : Bool)
    (u : g ≤ 1) : rendered (witness n g h b) i t = 0 := by
  cases t <;> simp [rendered,witness,surface,show "base" ≠ "edit" by decide] <;> grind

theorem feasible (g h : Rat) (b : Bool) (G H A : Nat)
    (l : 0 ≤ g) (r : 0 ≤ h) (u : g+h ≤ 1)
    (xg : (n:Rat)*g = G) (xh : (n:Rat)*h = H) :
    admissible (witness n g h b) G H A := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [witness,unitRange,surface]
    grind
  · simp only [witness,unitRange,dist,surface]
    grind
  · intro i
    simp [witness,show "base" ≠ "edit" by decide]
  · intro i t
    cases t <;> cases b <;> simp [witness,unitRange,show "base" ≠ "edit" by decide] <;> grind
  · intro t
    cases t <;> cases b <;>
      simp only [witness,constant] <;>
      simp [dist,show "base" ≠ "edit" by decide] <;> grind
  · cases b <;> simp only [witness,constant] <;> unfold dist <;> grind
  · intro t
    have z : ∀ i : Fin n, rendered (witness n g h b) i t = 0 := fun i => obsZero g h b i t (by grind)
    simp only [z]
    simp [witness,constant,dist]
    grind

theorem same (g h : Rat) (p : Plan n m) :
    run (witness n g h true) .annotation p = run (witness n g h false) .annotation p := by
  induction p with
  | stop => rfl
  | ask i next ih =>
    rw [run,run]
    exact ih _

theorem truth (g h : Rat) (b : Bool) (l : 0 ≤ g) (r : 0 ≤ h)
    (u : g+h ≤ 1) (p : (n:Rat) ≠ 0) :
    effect (witness n g h b) = if b then g+h else 0 := by
  have y (i : Fin n) : gold (witness n g h b) i true - gold (witness n g h b) i false =
      if b then g+h else 0 := by
    cases b <;> simp [gold,witness,surface,show "base" ≠ "edit" by decide] <;> grind
  unfold effect
  simp only [y,constant]
  grind

theorem pairLoss (l : List (Fin n)) (f : Fin n → Rat) (d : Rat) :
    (l.length:Rat)*d^2 ≤ 2*((l.map (fun i => (f i-d)^2)).sum +
      (l.map (fun i => (f i-0)^2)).sum) := by
  induction l with
  | nil => simp; grind
  | cons a l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have z : 0 ≤ (2*f a-d)*(2*f a-d) := by
      rcases (Rat.le_total : 0 ≤ 2*f a-d ∨ 2*f a-d ≤ 0) with h|h
      · exact Rat.mul_nonneg h h
      · have s := Rat.mul_nonneg (show 0 ≤ -(2*f a-d) by grind) (show 0 ≤ -(2*f a-d) by grind)
        grind
    simp
    grind

theorem compare (x y z : Rat) (pos : 0 < z) (h : z*x ≤ z*y) : x ≤ y := by
  by_cases q : y < x
  · have := Rat.mul_lt_mul_of_pos_left q pos
    grind
  · grind

theorem averages (a b d s : Rat) (pos : 0<s) (h : s*d^2 ≤ 2*(a+b)) :
    d^2/4 ≤ a/s ∨ d^2/4 ≤ b/s := by
  have ha := Rat.div_mul_cancel (a := a) (show s ≠ 0 by grind)
  have hb := Rat.div_mul_cancel (a := b) (show s ≠ 0 by grind)
  have hs : d^2 ≤ 2*(a/s+b/s) := by
    apply compare _ _ _ pos
    grind
  have h4 := Rat.div_mul_cancel (a := d^2) (show (4:Rat) ≠ 0 by decide)
  grind

theorem floorBound (e : Estimator n m) (G H A : Nat)
    (hn : 2 ≤ n) (cap : G+H+A ≤ n) :
    ∃ w : World n, admissible w G H A ∧
      (((G:Rat)+H)/n)^2 / 4 ≤ risk .annotation e w := by
  let g := (G:Rat)/n
  let h := (H:Rat)/n
  have pos : 0<(n:Rat) := Rat.natCast_pos.mpr (by omega)
  have nz : (n:Rat) ≠ 0 := by grind
  have xg : (n:Rat)*g=G := by unfold g; rw [Rat.mul_comm,Rat.div_mul_cancel nz]
  have xh : (n:Rat)*h=H := by unfold h; rw [Rat.mul_comm,Rat.div_mul_cancel nz]
  have l : 0 ≤ g := by apply compare _ _ _ pos; grind
  have r : 0 ≤ h := by apply compare _ _ _ pos; grind
  have u : g+h ≤ 1 := by
    apply compare _ _ _ pos
    have v : (G:Rat)+H ≤ (n:Rat) := by exact_mod_cast (show G+H ≤ n by omega)
    grind
  have add : ((G:Rat)+H)/n = g+h := by unfold g h; grind
  rw [add]
  let f := fun j => run (witness n g h false) .annotation
    (e.choose (witness n g h false).toPanel j)
  have key (b : Bool) : risk .annotation e (witness n g h b) =
      total (fun j => (f j - (if b then g+h else 0))^2) / (e.seeds:Rat) := by
    unfold risk
    rw [truth g h b l r u nz]
    cases b
    · rfl
    · simp only [same]
      rfl
  have t := pairLoss (List.finRange e.seeds) f (g+h)
  rw [List.length_finRange] at t
  rcases averages _ _ _ _ (Rat.natCast_pos.mpr e.positive) t with lhs|rhs
  · exact ⟨_,feasible g h true G H A l r u xg xh,by rw [key]; exact lhs⟩
  · exact ⟨_,feasible g h false G H A l r u xg xh,by rw [key]; exact rhs⟩
end Boundless.Curated.CS_H_CI_0089
#print axioms Boundless.Curated.CS_H_CI_0089.floorBound
