import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Churn
variable {S A : Type}

-- The controller minimizes true score plus a bounded independent error.
-- A tie may be broken in favor of any minimizer.
def possible (cost : A → ℚ) (a : A) (d : ℚ) :=
  ∃ e : A → ℚ, (∀ i, -d ≤ e i ∧ e i ≤ d) ∧
    ∀ i, cost a + e a ≤ cost i + e i

theorem gap (cost : A → ℚ) (a : A) (d : ℚ) (hd : 0 ≤ d) :
    possible cost a d ↔ ∀ i, cost a - cost i ≤ 2*d := by
  classical
  constructor
  · rintro ⟨e,h,b⟩ i
    linarith [(h a).1,(h i).2,b i]
  · intro h
    refine ⟨fun i => if i=a then -d else d,?_,?_⟩
    · intro i
      dsimp only; split <;> constructor <;> linarith
    · intro i
      simp only [ite_true]
      split
      · subst i; exact le_rfl
      · linarith [h i]

structure Edge (S : Type) where
  src : S
  dst : S
  price : ℚ
  churn : Bool

def path (d : ℚ) : S → List (Edge S) → S → Prop
  | x, [], y => x=y
  | x, e::es, y => x=e.src ∧ e.price ≤ d ∧ path d e.dst es y

def peak : List (Edge S) → ℚ
  | [] => 0
  | e::es => max e.price (peak es)

theorem limit (d : ℚ) (hd : 0 ≤ d) (x y : S) (es : List (Edge S)) :
    path d x es y ↔ path (peak es) x es y ∧ peak es ≤ d := by
  have mono : ∀ (l : List (Edge S)) (u : S) (a b : ℚ), a ≤ b →
      path a u l y → path b u l y := by
    intro l
    induction l with
    | nil => simp [path]
    | cons e l ih =>
      intro u a b le
      simp only [path]
      exact fun h => ⟨h.1,h.2.1.trans le,ih _ _ _ le h.2.2⟩
  constructor
  · induction es generalizing x with
    | nil => simp [path,peak,hd]
    | cons e es ih =>
      simp only [path,peak]
      rintro ⟨eq,h,t⟩
      obtain ⟨a,b⟩ := ih _ t
      exact ⟨⟨eq,le_max_left _ _,mono _ _ _ _ (le_max_right _ _) a⟩,max_le h b⟩
  · exact fun h => mono _ _ _ _ h.2 h.1

structure Loop (S : Type) where
  entry : List (Edge S)
  marked : Edge S
  back : List (Edge S)

def viable (x : S) (p : Loop S) (d : ℚ) :=
  p.marked.churn = true ∧ path d x p.entry p.marked.src ∧
    p.marked.price ≤ d ∧ path d p.marked.dst p.back p.marked.src

def need (p : Loop S) := max (peak p.entry) (max p.marked.price (peak p.back))

theorem threshold (x : S) (p : Loop S) (d : ℚ) (hd : 0 ≤ d) :
    viable x p d ↔ viable x p (need p) ∧ need p ≤ d := by
  have nonneg : ∀ es : List (Edge S), 0 ≤ peak es := by
    intro es
    induction es with
    | nil => exact le_rfl
    | cons e es ih => exact ih.trans (le_max_right _ _)
  have pos : 0 ≤ need p := (nonneg p.entry).trans (le_max_left _ _)
  unfold viable
  rw [limit d hd x, limit d hd p.marked.dst, limit (need p) pos x,
    limit (need p) pos p.marked.dst]
  have a : peak p.entry ≤ need p := le_max_left _ _
  have b : p.marked.price ≤ need p := (le_max_left _ _).trans (le_max_right _ _)
  have c : peak p.back ≤ need p := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · rintro ⟨m,⟨u,h⟩,k,v,l⟩
    exact ⟨⟨m,⟨u,a⟩,b,v,c⟩,max_le h (max_le k l)⟩
  · rintro ⟨⟨m,⟨u,_⟩,_,v,_⟩,h⟩
    exact ⟨m,⟨u,a.trans h⟩,b.trans h,v,c.trans h⟩

theorem minimum (x : S) (ps : Finset (Loop S))
    (live : ∃ p ∈ ps, viable x p (need p)) :
    ∃ p ∈ ps, viable x p (need p) ∧ ∀ d : ℚ, 0 ≤ d →
      ((∃ q ∈ ps, viable x q d) ↔ need p ≤ d) := by
  classical
  let good := ps.filter fun p => viable x p (need p)
  obtain ⟨r,hr,vr⟩ := live
  have h : good.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,vr⟩⟩
  obtain ⟨p,hp,best⟩ := Finset.exists_min_image good need h
  obtain ⟨mem,v⟩ := Finset.mem_filter.mp hp
  refine ⟨p,mem,v,fun d hd => ⟨?_,fun le => ⟨p,mem,(threshold x p d hd).mpr ⟨v,le⟩⟩⟩⟩
  rintro ⟨q,hq,u⟩
  obtain ⟨w,l⟩ := (threshold x q d hd).mp u
  exact (best q (Finset.mem_filter.mpr ⟨hq,w⟩)).trans l

end Churn
#print axioms Churn.limit
#print axioms Churn.minimum
