import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt

/- CS-A-ARCH-0043 (OP-AR1710). Exact snapshot rollback.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0043
open Finset
noncomputable section
open scoped Classical

abbrev Path := List ℕ
abbrev SetOfPaths := Finset Path

-- States label distinct bit patterns. Each allowed instruction takes one unit.
structure Device where
  n : ℕ
  start : Fin n
  step : Fin n → ℕ → Fin n
  allowed : Set Path
  single : ∀ x, [x] ∈ allowed

def state (d : Device) (v : Path) := v.foldl d.step d.start

def reaches (d : Device) (u v : Path) (r : ℕ) : Prop :=
  ∃ code : List Path, code.length ≤ r ∧ (∀ block ∈ code, block ∈ d.allowed) ∧
    code.flatten.foldl d.step (state d u) = state d v

def legal (T : SetOfPaths) (m : ℕ) (C : SetOfPaths) : Prop :=
  [] ∈ C ∧ C ⊆ T ∧ C.card ≤ m

def line (x : Path) := (range (x.length+1)).image (fun i => x.take i)

def covers (d : Device) (C : SetOfPaths) (v : Path) (r : ℕ) :=
  ∃ u ∈ C, reaches d u v r

-- Count placements by inclusion-exclusion over missed requests.
def candidates (T : SetOfPaths) (d : Device) (v : Path) (r : ℕ) :=
  T.filter (fun u => reaches d u v r)

def count (T V : SetOfPaths) (d : Device) (m : ℕ) (r : Path → ℕ) : ℤ :=
  ∑ S ∈ V.powerset, (-1:ℤ)^S.card *
    (if ∃ v ∈ S, reaches d [] v (r v) then 0 else
      ∑ j ∈ range m, (Nat.choose
        (((T.erase []) \ S.biUnion (fun v => candidates T d v (r v))).card) j : ℤ))

def FixedFrontier : Prop :=
  ∀ (T V : SetOfPaths) (d : Device) (m : ℕ) (r : Path → ℕ),
    [] ∈ T → V ⊆ T →
    count T V d m r = ((T.powerset.filter (fun C => legal T m C ∧
      ∀ v ∈ V, covers d C v (r v))).card : ℤ)

def chainOK (x : Path) (m r : ℕ) (d : Device) :=
  ∃ C, legal (line x) m C ∧ ∀ v ∈ line x, covers d C v r

def ordinary (d : Device) := ∀ b ∈ d.allowed, b.length = 1

-- A common state alphabet embedded in the token alphabet for hard examples.
def hard (d : Device) : Prop :=
  ordinary d ∧ (∃ x i j, i ≠ j ∧ d.step i x = d.step j x) ∧
  ∃ a b c : Fin d.n, d.step (d.step a b.val) c.val ≠ d.step a (d.step b c.val).val

def ChainFrontier : Prop :=
  (∀ (x : Path) (m r : ℕ), 1 ≤ m → m ≤ x.length →
    ((∀ d, chainOK x m r d) ↔ x.length / m ≤ r) ∧
    (∃ d, hard d ∧ ∀ j, chainOK x m j d ↔ x.length / m ≤ j)) ∧
  ∃ M : ℕ → ℕ, (∀ c : ℕ, ∃ N, ∀ k ≥ N, c * M k ≤ k) ∧
    ∀ x : Path, 0 < x.length → 1 ≤ M x.length ∧ M x.length ≤ x.length ∧
      ∀ d, chainOK x (M x.length) (Nat.log 2 x.length) d

def tree (T : SetOfPaths) := [] ∈ T ∧ ∀ v ∈ T, ∀ u : Path, u <+: v → u ∈ T
def leaves (T : SetOfPaths) := T.filter (fun v => ∀ w ∈ T, v <+: w → v = w)

-- A writer sees the full draft tree. There is no leaf signal at write time.
def online (T : SetOfPaths) (m : ℕ) (fee ratio : ℝ) (scale : Path → ℝ)
    (d : Device) : Prop :=
  ∃ write : Path → Bool, let C := T.filter (fun u => write u)
                         legal T m C ∧ ∀ v ∈ leaves T, ∃ r : ℕ,
                           covers d C v r ∧ fee*C.card + r ≤ ratio*scale v

def window (T : SetOfPaths) (v : Path) (budget : ℝ) :=
  T.filter (fun u => u <+: v ∧ ((v.length - u.length : ℕ) : ℝ) ≤ budget)

def packing (T : SetOfPaths) (m : ℕ) (fee ratio : ℝ) (scale : Path → ℝ) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧
    let W := fun v => window T v (ratio*scale v - fee*t)
    (∀ v ∈ leaves T, (W v).Nonempty) ∧
    ∀ S ⊆ leaves T, (∀ v ∈ S, [] ∉ W v) →
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (W v) (W w)) → S.card < t

def oracle (m : ℕ) (fee : ℝ) (v : Path) :=
  fee + if m = 1 then (v.length : ℝ) else min fee v.length

def TreeFrontier : Prop :=
  ∀ T m (fee : ℝ), tree T → 1 ≤ m → m ≤ T.card → 0 < fee →
    (∀ (scale : Path → ℝ), (∀ v ∈ leaves T, 0 < scale v) → ∀ ratio : ℝ,
      (∀ d, online T m fee ratio scale d) ↔ packing T m fee ratio scale) ∧
    (∃ d, hard d ∧
      (∀ (scale : Path → ℝ), (∀ v ∈ leaves T, 0 < scale v) → ∀ ratio : ℝ,
        online T m fee ratio scale d ↔ packing T m fee ratio scale) ∧
      ∀ v ∈ leaves T, ∀ b : ℝ,
      (∃ C, legal T m C ∧ ∃ r : ℕ, covers d C v r ∧ fee*C.card + r ≤ b) ↔
        oracle m fee v ≤ b)

-- An explicit unnormalized replay intercept from the uncovered radius tails.
def intercept (d : Device) (x : Path) (q : ℝ) (C : SetOfPaths) :=
  ∑ v ∈ line x, q^v.length *
    ∑ r ∈ range v.length, (if Disjoint C (candidates (line x) d v r) then (1:ℝ) else 0)

def envelope (d : Device) (x : Path) (m : ℕ) (q fee : ℝ) :=
  let z := ∑ v ∈ line x, q^v.length
  let F := (line x).powerset.filter (legal (line x) m)
  F.filter (fun C => ∀ B ∈ F, intercept d x q C - intercept d x q B ≤
    fee*z*((B.card : ℝ) - C.card))

def achieves (d : Device) (x : Path) (m : ℕ) (q fee : ℝ) (C : SetOfPaths) (b : ℝ) :=
  legal (line x) m C ∧ ∃ r : Path → ℕ, (∀ v ∈ line x, covers d C v (r v)) ∧
    fee*C.card + (∑ v ∈ line x, q^v.length * r v) / (∑ v ∈ line x, q^v.length) ≤ b

def Geometric : Prop :=
  ∀ d x m (q fee : ℝ), 1 ≤ m → m ≤ List.length x → 0 < q → q < 1 → 0 < fee →
    (envelope d x m q fee).Nonempty ∧
    ∀ C, C ∈ envelope d x m q fee ↔ legal (line x) m C ∧
      ∀ B b, achieves d x m q fee B b → achieves d x m q fee C b

def OpenProblem : Prop := FixedFrontier ∧ ChainFrontier ∧ TreeFrontier ∧ Geometric
end
end Boundless.Curated.CS_A_ARCH_0043
namespace Boundless.Curated.CS_A_ARCH_0043
open Finset
noncomputable section
open scoped Classical

theorem rootRun (d : Device) (v : Path) : reaches d [] v v.length := by
  refine ⟨v.map (fun a => [a]),by simp,?_,?_⟩
  · intro block h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact d.single a
  · have eq : (v.map (fun a => [a])).flatten = v := by
      induction v with
      | nil => rfl
      | cons a v ih => simp [ih]
    rw [eq];rfl

def dist (d : Device) (C : SetOfPaths) (v : Path) : ℕ :=
  if h : ∃ r, covers d C v r then Nat.find h else v.length

theorem dist_iff {d : Device} {C : SetOfPaths} (root : [] ∈ C) (v : Path) (r : ℕ) :
    dist d C v ≤ r ↔ covers d C v r := by
  have e : ∃ j, covers d C v j := ⟨_,[],root,rootRun d v⟩
  rw [dist,dite_eq_left e]
  constructor
  · intro h
    obtain ⟨u,hu,code,l,p,f⟩ := Nat.find_spec e
    exact ⟨u,hu,code,l.trans h,p,f⟩
  · exact Nat.find_min' e

theorem tailCount {d : Device} {x : Path} {C : SetOfPaths} {m : ℕ}
    (h : legal (line x) m C) (v : Path) :
    (∑ r ∈ range v.length, if Disjoint C (candidates (line x) d v r) then (1:ℝ) else 0) =
      (dist d C v : ℝ) := by
  have le : dist d C v ≤ v.length := (dist_iff h.1 _ _).mpr ⟨[],h.1,rootRun d v⟩
  have e : (range v.length).filter (fun r => Disjoint C (candidates (line x) d v r)) =
      range (dist d C v) := by
    ext r
    rw [mem_filter,mem_range,mem_range]
    constructor
    · rintro ⟨_,a⟩
      by_contra! l
      obtain ⟨u,hu,b⟩ := (dist_iff h.1 _ _).mp l
      exact disjoint_left.mp a hu (mem_filter.mpr ⟨h.2.1 hu,b⟩)
    · intro l
      refine ⟨l.trans_le le,disjoint_left.mpr ?_⟩
      intro u hu b
      exact l.not_ge ((dist_iff h.1 _ _).mpr ⟨u,hu,(mem_filter.mp b).2⟩)
  rw [← sum_filter,e]
  simp

def mass (x : Path) (q : ℝ) := ∑ v ∈ line x, q^v.length
def price (d : Device) (x : Path) (q fee : ℝ) (C : SetOfPaths) :=
  fee*C.card + intercept d x q C / mass x q

theorem rootLine (x : Path) : [] ∈ line x :=
  mem_image.mpr ⟨0,by simp,by simp⟩

theorem massPos (x : Path) {q : ℝ} (hq : 0 < q) : 0 < mass x q :=
  sum_pos (fun _ _ => pow_pos hq _) ⟨[],rootLine x⟩

theorem price_iff {d : Device} {x : Path} {C : SetOfPaths} {m : ℕ}
    {q fee b : ℝ} (hq : 0 < q) (h : legal (line x) m C) :
    achieves d x m q fee C b ↔ price d x q fee C ≤ b := by
  unfold price intercept
  simp_rw [tailCount h]
  constructor
  · rintro ⟨_,r,p,l⟩
    apply le_trans _ l
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (massPos x hq).le
    apply sum_le_sum
    intro v hv
    apply mul_le_mul_of_nonneg_left _ (pow_pos hq _).le
    exact_mod_cast (dist_iff h.1 v _).mpr (p v hv)
  · intro l
    exact ⟨h,dist d C,fun v _ => (dist_iff h.1 v _).mp le_rfl,l⟩

theorem envelope_iff {d : Device} {x : Path} {C : SetOfPaths} {m : ℕ}
    {q fee : ℝ} (hq : 0 < q) :
    C ∈ envelope d x m q fee ↔ legal (line x) m C ∧
      ∀ B, legal (line x) m B → price d x q fee C ≤ price d x q fee B := by
  have mem (B : SetOfPaths) : B ∈ (line x).powerset.filter (legal (line x) m) ↔
      legal (line x) m B := by
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.2.1,h⟩⟩
  unfold envelope
  dsimp only
  rw [mem_filter,mem]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro B
  rw [mem]
  apply imp_congr_right
  intro _
  unfold price
  have z := massPos x hq
  conv_rhs => rw [← mul_le_mul_iff_left₀ z,add_mul,add_mul,div_mul_cancel₀ _ z.ne',div_mul_cancel₀ _ z.ne']
  unfold mass
  constructor <;> intro h <;> linarith

theorem geometricAnswer : Geometric := by
  intro d x m q fee hm _ hq _ _
  constructor
  · let F := (line x).powerset.filter (legal (line x) m)
    have h : F.Nonempty := by
      have sub : ({[]} : SetOfPaths) ⊆ line x := singleton_subset_iff.mpr (rootLine x)
      exact ⟨{[]},mem_filter.mpr ⟨mem_powerset.mpr sub,by simp,sub,by simpa using hm⟩⟩
    obtain ⟨C,hc,p⟩ := exists_min_image F (price d x q fee) h
    refine ⟨C,(envelope_iff hq).mpr ⟨(mem_filter.mp hc).2,?_⟩⟩
    exact fun B hb => p B (mem_filter.mpr ⟨mem_powerset.mpr hb.2.1,hb⟩)
  · intro C
    rw [envelope_iff hq]
    apply and_congr_right
    intro hc
    constructor
    · intro p B b hb
      exact (price_iff hq hc).mpr ((p B hb.1).trans ((price_iff hq hb.1).mp hb))
    · intro p B hb
      exact (price_iff hq hc).mp (p B _ ((price_iff hq hb).mpr le_rfl))
end
end Boundless.Curated.CS_A_ARCH_0043
