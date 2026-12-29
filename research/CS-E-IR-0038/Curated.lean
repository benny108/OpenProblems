import Decode
import Boundless.Problems.Curated.IdealAlphaDcgRowSupportTwo

/-! CS-E-IR-0038. From the actual real logarithmic ranking objective to the
decoded cubic colouring test. Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Slots.Graph.Curated
open Boundless.Problems.Reserve.MachineModel
open Boundless.Problems.Curated.IdealAlphaDcgRowSupportTwo
open Slots.Graph.Machine.Fuel.Index

abbrev graph (m : Nat) (rs : List Vertex) : Instance := ⟨m,rs.length,rel rs⟩

theorem filterLength {m : Nat} (f : Fin m → Bool) :
    (Finset.univ.filter (fun t => f t = true)).card = ((List.finRange m).filter f).length := by
  rw [← List.toFinset_card_of_nodup (List.Pairwise.filter f (List.nodup_finRange m)),
    List.toFinset_filter,List.toFinset_finRange]

theorem valid {m : Nat} (rs : List Vertex)
    (inc : (rs.flatMap edges).Perm (List.range m ++ List.range m))
    (distinct : ∀ r ∈ rs, (edges r).Nodup) : RowSupportTwo (graph m rs) := by
  intro d
  change (Finset.univ.filter (fun t => rel rs d t = true)).card ≤ 2
  rw [filterLength]
  exact (support rs inc distinct d).le

theorem counts {m : Nat} (rs : List Vertex) (π : Fin m → Fin m) (j : Fin m) (t : Fin rs.length) :
    priorCount (graph m rs) π j t = hits π (rs.get t) j := by
  unfold hits
  rw [← filterLength]
  simp [priorCount,graph,rel]

theorem allRanksSum {m : Nat} (f : Fin m → ℝ) :
    (∑ i, f i) = ((List.finRange m).map f).sum := by
  simpa only [List.toFinset_finRange] using List.sum_toFinset f (List.nodup_finRange m)

noncomputable def L (i : Nat) := Real.log ((i:ℝ)+2)
theorem positive : 0 < L 0 := by
  apply Real.log_pos
  norm_num

theorem increasing (i j : Nat) (h : i < j) : L i < L j := by
  unfold L
  apply Real.log_lt_log (by positivity)
  exact add_lt_add_left (Nat.cast_lt.mpr h) _

theorem realScore {m : Nat} (rs : List Vertex) (π : Fin m → Fin m) :
    Boundless.Problems.Curated.IdealAlphaDcgRowSupportTwo.score (graph m rs) π =
      matrixScore (fun j => L 0 / L j) rs π := by
  unfold Boundless.Problems.Curated.IdealAlphaDcgRowSupportTwo.score matrixScore
  simp only [allRanksSum,L,Nat.cast_zero,zero_add]
  rfl

theorem encodeEqual (xs : List (List Bool)) :
    encodeList xs = Wire.encodeList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [encodeList,Wire.encodeList,ih]
    rfl

theorem inputEqual (m : Nat) (rs : List Vertex) :
    encodeInstance (graph m rs) = Wire.input m rs := by
  unfold encodeInstance Wire.input
  rw [encodeEqual]
  rfl

-- The clock bounds the measured driver. Decoding and machine compilation
-- are separate obligations for a polynomial time reduction.
theorem fromGoal (h : Goal) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      let x := encodeInstance (graph (3*n) rs)
      let N := x.length
      let P := polyBound (c*3^k) (k+1) N
      let out := decoded t c k x
      out.2.2 ≤ (36*N+31)*N+12*P + k*(3*P+(12*N+6)*N)+N+1+(10*N+5)+(4*N+5)+spaceBudget c k N+(3*N+3) ∧
      (out.1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨f,hf,opt⟩ := h
  obtain ⟨c,k,q,t,step⟩ := fpDecoded (K:=ℝ) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn rs len inc dist
  rw [inputEqual]
  apply step n hn L positive increasing rs len inc dist
  obtain ⟨π,b,ans,top⟩ := opt (graph (3*n) rs) (valid rs inc dist)
  have eq : Wire.encodeRanking π = encodeRanking π := rfl
  rw [inputEqual] at ans
  refine ⟨π,⟨fun _ _ e => b.1 e,b.2⟩,ans.trans eq.symm,?_⟩
  intro σ hs
  rw [← realScore rs σ,← realScore rs π]
  exact top σ ⟨fun {_ _} e => hs.1 _ _ e,hs.2⟩

#print axioms realScore
#print axioms fromGoal
end Slots.Graph.Curated
