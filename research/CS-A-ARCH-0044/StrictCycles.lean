import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/- CS-A-ARCH-0044. Bin Huang (@benny108), assisted by OpenAI Codex.
   The input weights are integer residuals b * duration - a * lag. -/
namespace StrictCycles
open Finset
variable {V : Type} [Fintype V]
abbrev Incoming (V : Type) := V → Finset (V × ℤ)
variable (G : Incoming V)

inductive Walk : V → V → ℕ → ℤ → Prop
  | nil (v) : Walk v v 0 0
  | push {x u v k d r} : Walk x u k d → (u,r) ∈ G v → Walk x v (k+1) (d+r)

def score (n k : ℕ) (d : ℤ) := (n : ℤ)*d+k

def phase : ℕ → V → ℤ
  | 0, _ => 0
  | k+1, v =>
    let s := insert (phase k v) ((G v).image fun e =>
      phase k e.1 + score (Fintype.card V) 1 e.2)
    s.sup' (insert_nonempty _ _) id

def feasible (a : V → ℤ) := ∀ v u r, (u,r) ∈ G v →
  a u + score (Fintype.card V) 1 r ≤ a v

def beats := ∀ v k d, Walk G v v k d → 0 < k → d < 0

theorem sound {a : V → ℤ} (h : feasible G a) : beats G := by
  have aux {u v k d} (w : Walk G u v k d) :
      a u + score (Fintype.card V) k d ≤ a v := by
    induction w with
    | nil => simp [score]
    | @push u v k d r _ e ih =>
      have q := h v u r e
      unfold score at *
      push_cast at *
      linarith
  intro v k d w z
  have t := aux w
  unfold score at t
  by_contra! m
  have f := mul_nonneg (Int.natCast_nonneg (Fintype.card V)) m
  omega

theorem rising (v : V) : Monotone (fun k => phase G k v) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [phase]
  exact le_sup' id (mem_insert_self _ _)

theorem edge {v u : V} {r : ℤ} (e : (u,r) ∈ G v) (k : ℕ) :
    phase G k u + score (Fintype.card V) 1 r ≤ phase G (k+1) v := by
  rw [phase]
  apply le_sup' id
  exact mem_insert_of_mem (mem_image.mpr ⟨(u,r),e,rfl⟩)

theorem witness {v : V} {k : ℕ} (h : phase G k v < phase G (k+1) v) :
    ∃ u r, (u,r) ∈ G v ∧ phase G (k+1) v = phase G k u + score (Fintype.card V) 1 r := by
  rw [phase] at h ⊢
  obtain ⟨t,m,e⟩ := exists_mem_eq_sup' (insert_nonempty (phase G k v)
    ((G v).image fun a => phase G k a.1 + score (Fintype.card V) 1 a.2)) id
  rcases mem_insert.mp m with q|q
  · exact (h.ne (e.trans q).symm).elim
  obtain ⟨⟨u,r⟩,p,rfl⟩ := mem_image.mp q
  exact ⟨u,r,p,e⟩

def shortTest := ∀ v k d, Walk G v v k d → 0 < k → k ≤ Fintype.card V → d < 0

theorem distinct (h : shortTest G) (k : ℕ) (small : k ≤ Fintype.card V)
    (v : V) (rise : ∀ j, k = j+1 → phase G j v < phase G k v) :
    ∃ S : Finset V, S.card = k+1 ∧ ∀ u ∈ S, ∃ j d, j ≤ k ∧ Walk G u v j d ∧
      phase G k v = phase G (k-j) u + score (Fintype.card V) j d := by
  classical
  induction k generalizing v with
  | zero =>
    refine ⟨{v},by simp,?_⟩
    intro u a
    obtain rfl := mem_singleton.mp a
    exact ⟨0,0,le_rfl,.nil _,by simp [score]⟩
  | succ k ih =>
    have t := rise k rfl
    obtain ⟨u,r,e,eq⟩ := witness G t
    have prev : ∀ j, k = j+1 → phase G j u < phase G k u := by
      intro j m
      subst k
      have f := edge G e j
      omega
    obtain ⟨S,c,a⟩ := ih (by omega) u prev
    have fresh : v ∉ S := by
      intro z
      obtain ⟨j,d,b,w,q⟩ := a v z
      have neg := h v (j+1) (d+r) (.push w e) (by omega) (by omega)
      have p : phase G (k-j) v ≤ phase G k v := rising G v (Nat.sub_le _ _)
      have m := mul_le_mul_of_nonneg_left (show d+r ≤ -1 by omega)
        (Int.natCast_nonneg (Fintype.card V))
      have bound : (j:ℤ)+1 ≤ Fintype.card V := by omega
      unfold score at eq q
      push_cast at eq q
      linarith
    refine ⟨insert v S,by rw [card_insert_of_notMem fresh,c],?_⟩
    intro x z
    rcases mem_insert.mp z with m|m
    · subst x
      exact ⟨0,0,by omega,.nil _,by simp [score]⟩
    obtain ⟨j,d,b,w,q⟩ := a x m
    refine ⟨j+1,d+r,by omega,.push w e,?_⟩
    rw [Nat.succ_sub_succ_eq_sub]
    unfold score at eq q ⊢
    push_cast at *
    linarith

theorem complete (n : ℕ) (hn : n+1 = Fintype.card V) :
    shortTest G → feasible G (phase G n) := by
  intro h v u r e
  apply (edge G e n).trans
  by_contra! t
  obtain ⟨S,c,_⟩ := distinct G h (n+1) hn.le v (by
    intro j q
    have : j = n := by omega
    subst j
    exact t)
  have := card_le_univ S
  omega


theorem exactTest (n : ℕ) (hn : n+1 = Fintype.card V) :
    beats G ↔ feasible G (phase G n) :=
  ⟨fun h => complete G n hn (fun v k d w p _ => h v k d w p),sound G⟩

theorem blocker (n : ℕ) (hn : n+1 = Fintype.card V)
    (fail : ¬ feasible G (phase G n)) :
    ∃ v k d, Walk G v v k d ∧ 0 < k ∧ k ≤ Fintype.card V ∧ 0 ≤ d := by
  have bad := mt (complete G n hn) fail
  unfold shortTest at bad
  push Not at bad
  exact bad

theorem stop (n : ℕ) :
    feasible G (phase G n) ↔ phase G (n+1) = phase G n := by
  constructor
  · intro h
    funext v
    apply le_antisymm _ (rising G v (Nat.le_succ n))
    by_contra! t
    obtain ⟨u,r,e,q⟩ := witness G t
    exact t.not_ge (q.le.trans (h v u r e))
  · intro eq v u r e
    have q := edge G e n
    rwa [eq] at q

end StrictCycles
#print axioms StrictCycles.exactTest
#print axioms StrictCycles.blocker
#print axioms StrictCycles.stop
