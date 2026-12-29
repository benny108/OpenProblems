import Curated
import GapSupport
/-! Inverse-polynomial additive precision suffices on the reduction family.
Bin Huang (@benny108), assisted by OpenAI Codex. CS-E-IR-0038. -/
namespace Slots.Graph.Curated
open Boundless.Problems.Curated.IdealAlphaDcgRowSupportTwo

theorem adjacent (x y : ℝ) (hx : 1 < x) (hy : y = x + 1) :
    1 / (2 * y ^ 3) ≤ Real.log 2 / Real.log x - Real.log 2 / Real.log y := by
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  have lx := Real.log_pos hx
  have ly := Real.log_pos (show 1 < y by linarith)
  have base : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at *
    linarith
  have ratio : 1/y ≤ Real.log y - Real.log x := by
    rw [← Real.log_div py.ne' px.ne']
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos py px))
    rw [inv_div]
    field_simp
    linarith
  calc
    _ = ((1:ℝ)/2 * (1/y)) / (y*y) := by field_simp
    _ ≤ (Real.log 2 * (Real.log y - Real.log x)) / (Real.log x * Real.log y) := by
      apply div_le_div₀
      · exact mul_nonneg (by linarith) (by linarith [one_div_pos.mpr py])
      · exact mul_le_mul base ratio (by positivity) (by linarith)
      · exact mul_pos lx ly
      · exact mul_le_mul ((Real.log_le_self px.le).trans (by linarith))
          (Real.log_le_self py.le) ly.le py.le
    _ = _ := by field_simp

noncomputable def w (j : Nat) := L 0 / L j
noncomputable def tolerance (n : Nat) : ℝ := 1 / (8 * (2*(n:ℝ)+2)^3)

theorem separation (n : Nat) (hn : 0 < n) :
    4 * tolerance n ≤ w (2*n-1) - w (2*n) := by
  have h := adjacent ((↑(2*n-1 : Nat):ℝ)+2) (2*(n:ℝ)+2) (by
    have : 0 ≤ (↑(2*n-1 : Nat):ℝ) := by positivity
    linarith) (by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    ring)
  simp only [tolerance,w,L,Nat.cast_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat] at *
  convert h using 1
  field_simp
  norm_num

theorem zones (n : Nat) (hn : 0 < n) :
    ∃ u v : ℝ, v < u ∧ ∀ j : Nat, Zone u v ⟨w j,block n j,Level.first⟩ := by
  have dec (i j : Nat) (ij : i < j) : w j < w i := by
    apply ratioDecrease _ _ _ positive _ (increasing i j ij)
    cases i with
    | zero => exact positive
    | succ i => exact positive.trans (increasing 0 (i+1) (by omega))
  let u := (w (n-1)+w n)/2
  let v := (w (2*n-1)+w (2*n))/2
  have first := dec (n-1) n (by omega)
  have last := dec (2*n-1) (2*n) (by omega)
  have weak (i j : Nat) (le : i≤j) : w j ≤ w i := by
    by_cases q : i=j
    · grind
    · have := dec i j (by omega); grind
  have mid := weak n (2*n-1) (by omega)
  have gap (x y : ℝ) (lt : y<x) : y<(x+y)/2 ∧ (x+y)/2<x := by
    constructor <;> linarith
  have f : w n < u ∧ u < w (n-1) := gap _ _ first
  have l : w (2*n) < v ∧ v < w (2*n-1) := gap _ _ last
  have h : v<u := by grind
  have sep : ∀ j : Nat, Zone u v ⟨w j,block n j,Level.first⟩ := by
    intro j
    unfold block
    split
    · change u < w j
      have := weak j (n-1) (by omega)
      grind
    · split
      · change v < w j ∧ w j < u
        have := weak n j (by omega)
        have := weak j (2*n-1) (by omega)
        grind
      · change w j < v
        have := weak (2*n) j (by omega)
        grind
  exact ⟨u,v,h,sep⟩

local notation "objective" => Boundless.Problems.Curated.IdealAlphaDcgRowSupportTwo.score

section
variable (n : Nat) (hn : 0 < n) (rs : List Vertex) (len : rs.length = 2*n)
    (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (dist : ∀ r ∈ rs, (edges r).Nodup)

include len inc dist in
theorem scaled (π : Fin (3*n) → Fin (3*n)) (b : bij π) :
    4 * objective (graph (3*n) rs) π = Slots.Graph.score n w rs (ids π) := by
  rw [realScore,sameScore n (fun j => L 0 / L j) rs len inc dist π b]
  exact (scoreIdentity n w _ (allRanks n rs _ _ len List.nodup_range inc dist (encodeOrder π b))).symm

include hn len inc dist in
theorem attainable :
    (∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
    ∃ π : Fin (3*n) → Fin (3*n), Function.Bijective π ∧
      4 * objective (graph (3*n) rs) π = ceiling n w := by
  obtain ⟨u,v,h,sep⟩ := zones n hn
  rw [← (equivalence n w u v h sep rs _ len List.nodup_range inc dist).2]
  constructor
  · rintro ⟨order,po,hit⟩
    obtain ⟨π,b,rfl⟩ := decodeOrder order po
    exact ⟨π,⟨fun {_ _} e => b.1 _ _ e,b.2⟩,(scaled n rs len inc dist π b).trans hit⟩
  · rintro ⟨π,b,hit⟩
    have bc : bij π := ⟨fun _ _ e => b.1 e,b.2⟩
    exact ⟨ids π,encodeOrder π bc,(scaled n rs len inc dist π bc).symm.trans hit⟩

include hn len inc dist in
theorem penalized (π : Fin (3*n) → Fin (3*n)) (b : Function.Bijective π)
    (bad : ¬ ∀ r ∈ rs, ((edges r).map (fun i => paint n ((ids π).idxOf i))).Perm [0,1,2]) :
    4 * (objective (graph (3*n) rs) π + tolerance n) ≤ ceiling n w := by
  have bc : bij π := ⟨fun _ _ e => b.1 e,b.2⟩
  have g := allRanks n rs _ _ len List.nodup_range inc dist (encodeOrder π bc)
  have gap := logGap n hn (fun i => Real.log (i:ℝ))
    (fun i j hi lt => Real.log_lt_log (by positivity) (Nat.cast_lt.mpr lt))
    (by
      intro i j hi hj
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]) _ g (by
      intro ok
      apply bad
      intro r hr
      exact extract n (ids π) r (ok _ (List.mem_map.mpr ⟨r,hr,rfl⟩)))
  rw [mul_add,scaled n rs len inc dist π bc]
  refine le_trans (add_le_add (le_refl _) (separation n hn)) ?_
  have ew : w = fun j : Nat => Real.log 2 / Real.log ((j:ℝ)+2) := by funext j; simp [w,L]
  simpa only [Slots.Graph.score,ew,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,zero_add] using gap

include hn len inc dist in
theorem robust (π : Fin (3*n) → Fin (3*n)) (b : Function.Bijective π)
    (near : ∀ σ : Fin (3*n) → Fin (3*n), Function.Bijective σ →
      objective (graph (3*n) rs) σ < objective (graph (3*n) rs) π + tolerance n) :
    (∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
    ∀ r ∈ rs, ((edges r).map (fun i => paint n ((ids π).idxOf i))).Perm [0,1,2] := by
  constructor
  · intro yes
    obtain ⟨σ,bs,eq⟩ := (attainable n hn rs len inc dist).mp yes
    by_contra bad
    linarith only [eq,near σ bs,penalized n hn rs len inc dist π b bad]
  · intro ok
    exact ⟨_,ok⟩
end

theorem upper (n : Nat) : ceiling n w ≤ 24 * (n:ℝ) := by
  have bound (xs : List Nat) :
      (xs.map (fun j => w j * gain (block n j))).sum ≤ 4 * (xs.length:ℝ) := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      have p : 0 < L j := by unfold L; apply Real.log_pos; linarith [(Nat.cast_nonneg (α:=ℝ) j)]
      have base : L 0 ≤ L j := by
        cases j with
        | zero => exact le_rfl
        | succ j => exact (increasing 0 _ (Nat.succ_pos j)).le
      have weight : w j ≤ 1 := (div_le_one p).mpr base
      have term : w j * gain (block n j) ≤ 4 := by
        cases block n j <;> simp only [gain] <;> linarith
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith
  have size := (blocks n).length_eq
  simp only [List.length_append,List.length_range] at size
  exact (bound _).trans (by rw [size]; push_cast; linarith)

noncomputable def ε (n : Nat) : ℝ := 1 / (100 * (3*(n:ℝ)+1)^4)

theorem precision (n : Nat) (hn : 0 < n) : ε n * (6 * (n:ℝ)) < tolerance n := by
  unfold ε tolerance
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by positivity)]
  have h₁ : 2*(n:ℝ)+2 ≤ 3*(n:ℝ)+1 := by linarith
  calc
    _ ≤ 1*(6*(n:ℝ))*(8*(3*(n:ℝ)+1)^3) := by gcongr
    _ < 1*(100*(3*(n:ℝ)+1)^4) := by
      rw [pow_succ _ 3]
      nlinarith only [mul_pos (show 0 < 100*(3*(n:ℝ)+1)-48*(n:ℝ) by linarith)
        (show 0 < (3*(n:ℝ)+1)^3 by positivity)]

theorem relative (n : Nat) (hn : 0 < n) (rs : List Vertex) (len : rs.length = 2*n)
    (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (dist : ∀ r ∈ rs, (edges r).Nodup)
    (π : Fin (3*n) → Fin (3*n)) (b : Function.Bijective π)
    (approx : ∀ σ : Fin (3*n) → Fin (3*n), Function.Bijective σ →
      (1 - ε n) * objective (graph (3*n) rs) σ ≤ objective (graph (3*n) rs) π) :
    (∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
    ∀ r ∈ rs, ((edges r).map (fun i => paint n ((ids π).idxOf i))).Perm [0,1,2] := by
  apply robust n hn rs len inc dist π b
  intro σ bs
  have bc : bij σ := ⟨fun _ _ e => bs.1 e,bs.2⟩
  obtain ⟨u,v,h,sep⟩ := zones n hn
  have cap := (equivalence n w u v h sep rs _ len List.nodup_range inc dist).1 _ (encodeOrder σ bc)
  rw [← scaled n rs len inc dist σ bc] at cap
  have lim : objective (graph (3*n) rs) σ ≤ 6*(n:ℝ) := by linarith only [cap,upper n]
  have slack := (mul_le_mul_of_nonneg_left lim (show 0 ≤ ε n by unfold ε; positivity)).trans_lt
    (precision n hn)
  linarith only [approx σ bs,slack]

#print axioms separation
#print axioms attainable
#print axioms penalized
#print axioms robust
#print axioms relative
end Slots.Graph.Curated
