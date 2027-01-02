import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
-- CS-A-ARCH-0045. Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Remap
open Finset
variable {P D E : Type} [Fintype D]
def congestion (load : D → E → ℚ) (t : ℚ) :=
  ∀ e, (∑ i, load i e) ≤ t

theorem approx (ok : P → Prop) (candidate : P → D → E → ℚ)
    (score : P → ℚ) (best : P) (minim : ∀ p, ok p → score best ≤ score p)
    (upper : ∀ i e, candidate best i e ≤ score best)
    (p : P) (hp : ok p) (other : D → E → ℚ)
    (pos : ∀ i e, 0 ≤ other i e)
    (lower : ∀ t, (∀ i e, other i e ≤ t) → score p ≤ t)
    (opt : ℚ) (bound : congestion other opt) :
    congestion (candidate best) ((Fintype.card D : ℚ)*opt) := by
  have h : score best ≤ opt := by
    apply (minim p hp).trans
    apply lower
    intro i e
    exact (single_le_sum (f := fun j => other j e) (fun j _ => pos j e)
      (mem_univ i)).trans (bound e)
  intro e
  calc
    _ ≤ ∑ _i : D, opt := sum_le_sum fun i _ => (upper i e).trans h
    _ = _ := by simp

omit [Fintype D] in
theorem widest {R : Type} (paths : D → Finset R)
    (live : ∀ i, (paths i).Nonempty) (cost : D → R → ℚ) :
    ∃ route : D → R, (∀ i, route i ∈ paths i) ∧
      ∀ i r, r ∈ paths i → cost i (route i) ≤ cost i r := by
  classical
  have h (i : D) := exists_min_image (paths i) (cost i) (live i)
  exact ⟨fun i => (h i).choose,fun i => (h i).choose_spec.1,
    fun i => (h i).choose_spec.2⟩

theorem select [Fintype E] [Nonempty E] [Nonempty D] {R : Type}
    (places : Finset P) (hp : places.Nonempty)
    (paths : P → D → Finset R) (live : ∀ p ∈ places, ∀ i, (paths p i).Nonempty)
    (load : P → D → R → E → ℚ) (pos : ∀ p i r e, 0 ≤ load p i r e) :
    ∃ p ∈ places, ∃ route : D → R, (∀ i, route i ∈ paths p i) ∧
      ∀ q ∈ places, ∀ alt : D → R, (∀ i, alt i ∈ paths q i) →
        ∀ t, congestion (fun i => load q i (alt i)) t →
          congestion (fun i => load p i (route i)) ((Fintype.card D : ℚ)*t) := by
  classical
  let c := fun p i r => univ.sup' univ_nonempty (load p i r)
  let f := fun p : {p // p ∈ places} =>
    (widest (paths p.val) (live _ p.property) (c p.val)).choose
  have spec (p : {p // p ∈ places}) :=
    (widest (paths p.val) (live _ p.property) (c p.val)).choose_spec
  let score := fun p => univ.sup' univ_nonempty (fun i => c p.val i (f p i))
  have ne : places.attach.Nonempty := by
    obtain ⟨p,h⟩ := hp
    exact ⟨⟨p,h⟩,mem_attach _ _⟩
  obtain ⟨p,_,low⟩ := exists_min_image places.attach score ne
  refine ⟨p.val,p.property,f p,(spec p).1,?_⟩
  intro q hq alt ha t ht
  let v : {p // p ∈ places} := ⟨q,hq⟩
  apply approx (fun a => a ∈ places.attach) (fun a i => load a.val i (f a i)) score p low
    _ v (mem_attach _ _) (fun i => load q i (alt i)) (fun i e => pos _ _ _ e) _ t ht
  · intro i e
    have h : load p.val i (f p i) e ≤ c p.val i (f p i) :=
      le_sup' (f := load p.val i (f p i)) (mem_univ e)
    exact h.trans (le_sup' (f := fun j => c p.val j (f p j)) (mem_univ i))
  · intro z hz
    apply sup'_le
    intro i _
    exact ((spec v).2 i (alt i) (ha i)).trans (sup'_le _ _ (fun e _ => hz i e))
end Remap
#print axioms Remap.select
