import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Tactic.Linarith

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace UniversalLease
open Set

-- W indexes traces, H indexes visible histories. Each trace tests a
-- finite table up to its own completion cutoff, with no common time cap.
theorem uniform {W H A : Type} [Finite A] (seen : W → Finset H)
    (passes : ∀ w, (↥(seen w) → A) → Prop) :
    (∃ π : H → A, ∀ w, passes w (fun h => π h.val)) ↔
    ∀ f : Finset W, ∃ π : H → A, ∀ w ∈ f, passes w (fun h => π h.val) := by
  constructor
  · rintro ⟨π,hπ⟩ f
    exact ⟨π,fun w _ => hπ w⟩
  intro small
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let good : W → Set (H → A) := fun w => {π | passes w (fun h => π h.val)}
  have closed : ∀ w, IsClosed (good w) := by
    intro w
    have c : Continuous (fun π : H → A => fun h : ↥(seen w) => π h.val) :=
      continuous_pi fun h => continuous_apply h.val
    exact (isClosed_discrete {a | passes w a}).preimage c
  by_contra bad
  have empty : Disjoint univ (⋂ w, good w) := by
    exact Set.disjoint_left.mpr fun π _ hp => bad ⟨π,mem_iInter.mp hp⟩
  obtain ⟨f,hf⟩ := isCompact_univ.elim_finite_subfamily_closed good closed empty
  obtain ⟨π,hπ⟩ := small f
  exact Set.disjoint_left.mp hf (mem_univ π) (mem_iInter₂.mpr hπ)

-- N=n+1, initial d tokens each, one hidden last job with pause n*d.
theorem hidden (n d : ℕ) (hd : 0 < d) :
    (n+1)*d+1+n*d = 2*((n+1)*d+1)-(d+1) ∧
    (n+1)*d+1+n*d ≤ 2*((n+1)*d+1) := by
  rw [Nat.add_mul,one_mul]
  omega
end UniversalLease
#print axioms UniversalLease.uniform
