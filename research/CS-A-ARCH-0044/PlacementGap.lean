import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
/- OP-AR1709. Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace PlacementGap
variable {V I C : Type} [Fintype V] [DecidableEq C]
variable (owner : V → I) (b : ℕ)

def packing (f : I → C) :=
  ∀ c : C, Fintype.card {x : V // f (owner x) = c} = b

def localOnly (e : V ≃ C × Fin b) :=
  ∀ x y, owner x = owner y → (e x).1 = (e y).1

theorem realize (f : I → C) (h : packing owner b f) :
    ∃ e : V ≃ C × Fin b, localOnly owner b e := by
  let g := fun x => f (owner x)
  let a := fun c => Fintype.equivOfCardEq
    (show Fintype.card {x : V // g x = c} = Fintype.card (Fin b) by
      rw [Fintype.card_fin]; exact h c)
  let e := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaEquivProd C (Fin b)))
  refine ⟨e,?_⟩
  intro x y t
  exact congrArg f t

theorem recover (rep : I → V) (hr : ∀ i, owner (rep i) = i)
    (e : V ≃ C × Fin b) (h : localOnly owner b e) :
    ∃ f : I → C, packing owner b f := by
  let f := fun i => (e (rep i)).1
  have a (x : V) : f (owner x) = (e x).1 := h _ _ (hr _)
  refine ⟨f,fun c => ?_⟩
  let q : {x : V // f (owner x) = c} ≃ Fin b :=
    { toFun := fun x => (e x.val).2
      invFun := fun j => ⟨e.symm (c,j),by rw [a,e.apply_symm_apply]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change e.symm (c,(e x.val).2) = x.val
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext (x.property.symm.trans (a _)) rfl
      right_inv := by intro j; simp }
  exact (Fintype.card_congr q).trans (Fintype.card_fin b)

-- Symmetric unit-delay arcs and a unit load at every occupied processor.
def valid (H : ℕ) (e : V ≃ C × Fin b) (limit : ℕ) :=
  1 ≤ limit ∧ ∀ x y, x ≠ y → owner x = owner y →
    1 + (if (e x).1 = (e y).1 then 1 else H) ≤ limit

theorem gap (rep : I → V) (hr : ∀ i, owner (rep i) = i)
    (H : ℕ) (large : 2 ≤ H) :
    (∃ f : I → C, packing owner b f) ↔
    ∃ e : V ≃ C × Fin b, valid owner b H e 2 := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨e,a⟩ := realize owner b f h
    exact ⟨e,by decide,fun x y _ t => by simp [a x y t]⟩
  · rintro ⟨e,_,a⟩
    apply recover owner b rep hr e
    intro x y t
    by_contra ne
    have q := a x y (fun r => ne (by rw [r])) t
    rw [ite_eq_right ne] at q
    omega


theorem hardSide (rep : I → V) (hr : ∀ i, owner (rep i) = i)
    (no : ¬ ∃ f : I → C, packing owner b f)
    (H : ℕ) (e : V ≃ C × Fin b) (t : ℕ) (v : valid owner b H e t) : H+1 ≤ t := by
  have p : ¬ localOnly owner b e := fun h => no (recover owner b rep hr e h)
  unfold localOnly at p
  push Not at p
  obtain ⟨x,y,a,z⟩ := p
  have q := v.2 x y (fun r => z (by rw [r])) a
  rw [ite_eq_right z] at q
  omega

omit [Fintype V] in
theorem ceiling (H : ℕ) (hp : 1 ≤ H) (e : V ≃ C × Fin b) :
    valid owner b H e (H+1) := by
  refine ⟨by omega,?_⟩
  intro x y _ _
  split <;> omega

omit [Fintype V] in
theorem floorTwo (x y : V) (ne : x ≠ y) (same : owner x = owner y)
    (H : ℕ) (hp : 1 ≤ H) (e : V ≃ C × Fin b) (t : ℕ)
    (v : valid owner b H e t) : 2 ≤ t := by
  have q := v.2 x y ne same
  split at q <;> omega

end PlacementGap
#print axioms PlacementGap.gap
#print axioms PlacementGap.hardSide
#print axioms PlacementGap.ceiling
#print axioms PlacementGap.floorTwo
