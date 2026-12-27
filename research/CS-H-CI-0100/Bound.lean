import Init

/-!
CS-H-CI-0100 (LLM-2). Sharp transport bounds for synthetic treatment effects.
Bin Huang (@benny108), assisted by OpenAI Codex. See README.md for the model and sources.
-/
namespace Boundless.Curated.CS_H_CI_0100

abbrev Vector (n : Nat) := Fin n → Rat
abbrev Surface (n : Nat) := Bool → Vector n
def total {n : Nat} (f : Vector n) := ((List.finRange n).map f).sum
def unit (x : Rat) := 0 ≤ x ∧ x ≤ 1
def law {n : Nat} (w : Vector n) := (∀ i, 0 ≤ w i) ∧ total w = 1
def distance (x y : Rat) := if x ≤ y then y-x else x-y

/-- Strata are pre-treatment text profiles. The calibration law covers
the whole source. The nominal real law is conditional on the requested group. -/
structure Study (n : Nat) where
  source : Vector n
  group : Fin n → Bool
  nominal : Vector n
  generated : Surface n
  budget : Bool → Rat
  contamination : Rat

variable {n : Nat}
def inGroup (d : Study n) (w : Vector n) :=
  law w ∧ ∀ i, d.group i = false → w i = 0

def valid (d : Study n) :=
  law d.source ∧ inGroup d d.nominal ∧ (∀ b i, unit (d.generated b i)) ∧
  (∀ b, unit (d.budget b)) ∧ unit d.contamination

def calibrated (d : Study n) (y : Surface n) :=
  (∀ b i, unit (y b i)) ∧
  ∀ b, total (fun i => d.source i * distance (y b i) (d.generated b i)) ≤ d.budget b

def mix (d : Study n) (v : Vector n) : Vector n :=
  fun i => (1-d.contamination)*d.nominal i + d.contamination*v i

def atom (j : Fin n) : Vector n := fun i => if i=j then 1 else 0

def contrast (w : Vector n) (y : Surface n) (b : Bool) :=
  total fun i => w i * (y b i - y (!b) i)

def bias (d : Study n) (estimate : Rat) (b : Bool) (v : Vector n) (y : Surface n) :=
  contrast (mix d v) y b - (if b then estimate else -estimate)

/-- Candidate prices depend only on the two profile laws. Zero-source
coordinates have no calibration cost and require no division. -/
def price (d : Study n) (w : Vector n) (r : Rat) :=
  r=0 ∨ ∃ i, 0 < d.source i ∧ r = w i / d.source i

def penalty (d : Study n) (w cap : Vector n) (r : Rat) :=
  total fun i => cap i * max 0 (w i-r*d.source i)

def certificate (d : Study n) (estimate : Rat) (b : Bool) (j : Fin n) (r t : Rat) :=
  let w := mix d (atom j)
  bias d estimate b (atom j) d.generated +
    r*d.budget b + penalty d w (fun i => 1-d.generated b i) r +
    t*d.budget (!b) + penalty d w (d.generated (!b)) t

/-- Each signed worst-case bias is attained. Its exact value is the
maximum over in-group vertices of the minimum over finite price pairs. -/
def OpenProblem : Prop :=
  ∀ (n : Nat) (d : Study n), valid d → ∀ (estimate : Rat) (b : Bool),
    ∃ (j : Fin n) (y : Surface n) (B : Rat),
      d.group j = true ∧ calibrated d y ∧ bias d estimate b (atom j) y = B ∧
      (∀ v z, inGroup d v → calibrated d z → bias d estimate b v z ≤ B) ∧
      (∀ i, d.group i = true →
        ∃ r t, price d (mix d (atom i)) r ∧ price d (mix d (atom i)) t ∧
          certificate d estimate b i r t ≤ B) ∧
      (∀ r t, price d (mix d (atom j)) r → price d (mix d (atom j)) t →
        B ≤ certificate d estimate b j r t)

end Boundless.Curated.CS_H_CI_0100

namespace Boundless.Curated.CS_H_CI_0100
variable {n : Nat}
theorem scale {x y z : Rat} (p : 0≤z) (h : x≤y) : z*x≤z*y := by
  have := Rat.mul_nonneg p (show 0≤y-x by grind)
  grind

theorem pointBound (w s r x c D : Rat) (hw : 0≤w) (hs : 0≤s) (hr : 0≤r)
    (hc : 0≤c) (hD : 0≤D) (a : x≤c) (b : x≤D) :
    w*x ≤ r*(s*D)+c*max 0 (w-r*s) := by
  have m0 := scale hc (show 0≤max 0 (w-r*s) by grind)
  have m1 := scale hc (show w-r*s≤max 0 (w-r*s) by grind)
  have p := Rat.mul_nonneg hr hs
  have h := scale p b
  by_cases e : 0≤w-r*s
  · have := scale e a
    grind
  · have j := scale hw b
    have := scale hD (show w≤r*s by grind)
    grind

theorem mono (f g : Vector n) (h : ∀ i, f i≤g i) : total f≤total g := by
  unfold total
  induction List.finRange n with
  | nil => exact Rat.le_refl
  | cons i xs ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]; have := h i; grind

theorem plus (f g : Vector n) :
    total (fun i => f i+g i)=total f+total g := by
  unfold total
  induction List.finRange n with
  | nil => simp; grind
  | cons i xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem mult (c : Rat) (f : Vector n) : total (fun i => c*f i)=c*total f := by
  unfold total
  induction List.finRange n with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem pricePos {d : Study n} {w : Vector n} {r : Rat}
    (hw : ∀ i, 0≤w i) (pr : price d w r) : 0≤r := by
  rcases pr with e|⟨i,hi,rfl⟩
  · grind
  · have := Rat.div_mul_cancel (a:=w i) (show d.source i ≠ 0 by grind)
    have h := hw i
    by_cases q : w i/d.source i < 0
    · have := Rat.mul_lt_mul_of_pos_left q hi; grind
    · grind

theorem weights {d : Study n} (hd : valid d) (j i : Fin n) :
    0≤mix d (atom j) i := by
  have t := hd.2.2.2.2
  have := Rat.mul_nonneg (show 0≤1-d.contamination by have := t.2; grind) (hd.2.1.1.1 i)
  have := Rat.mul_nonneg t.1 (show 0≤atom j i by unfold atom; grind)
  unfold mix
  grind

def cost (d : Study n) (y : Surface n) (b : Bool) (i : Fin n) :=
  d.source i * distance (y b i) (d.generated b i)

theorem weakDual {d : Study n} (hd : valid d) (estimate : Rat) (b : Bool)
    (j : Fin n) (y : Surface n) (hy : calibrated d y) (r t : Rat)
    (pr : price d (mix d (atom j)) r) (pt : price d (mix d (atom j)) t) :
    bias d estimate b (atom j) y ≤ certificate d estimate b j r t := by
  let w := mix d (atom j)
  let m := d.generated
  let A := fun i => (1-m b i)*max 0 (w i-r*d.source i)
  let B := fun i => m (!b) i*max 0 (w i-t*d.source i)
  have hr := pricePos (weights hd j) pr
  have ht := pricePos (weights hd j) pt
  have dx (x z : Rat) : 0≤distance x z ∧ x-z≤distance x z ∧ z-x≤distance x z := by
    unfold distance; grind
  have point (i : Fin n) : w i*(y b i-y (!b) i) ≤
      w i*(m b i-m (!b) i) + r*cost d y b i + A i + t*cost d y (!b) i + B i := by
    have hw : 0≤w i := weights hd j i
    have a : unit (m b i) := hd.2.2.1 b i
    have c : unit (m (!b) i) := hd.2.2.1 (!b) i
    have e := hy.1 b i
    have f := hy.1 (!b) i
    unfold unit at a c e f
    have x := pointBound (w i) _ r (y b i-m b i) (1-m b i) _ hw (hd.1.1 i) hr
      (by grind) (dx (y b i) (m b i)).1 (by grind) (dx _ _).2.1
    have z := pointBound (w i) _ t (m (!b) i-y (!b) i) (m (!b) i) _ hw (hd.1.1 i) ht
      c.1 (dx (y (!b) i) (m (!b) i)).1 (by grind) (dx _ _).2.2
    unfold A B cost
    unfold m at *
    grind
  have sum := mono _ _ point
  simp only [plus,mult] at sum
  have ar := scale hr (show total (cost d y b) ≤ d.budget b from hy.2 b)
  have at' := scale ht (show total (cost d y (!b)) ≤ d.budget (!b) from hy.2 (!b))
  change contrast w y b - _ ≤ contrast w m b - _ + r*d.budget b + total A + t*d.budget (!b) + total B
  unfold contrast
  grind
end Boundless.Curated.CS_H_CI_0100
#print axioms Boundless.Curated.CS_H_CI_0100.weakDual

namespace Boundless.Curated.CS_H_CI_0100
variable {n : Nat}
theorem single (j : Fin n) (f : Vector n) :
    total (fun i => atom j i*f i) = f j := by
  have h (l : List (Fin n)) (nd : l.Nodup) :
      (l.map (fun i => atom j i*f i)).sum = if j ∈ l then f j else 0 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨ni,d⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.sum_cons,ih d]
      by_cases e : i=j
      · subst i; simp [atom,ni]; grind
      · simp [atom,e,Ne.symm e]; grind
  unfold total
  rw [h _ (List.nodup_finRange n),ite_eq_left (by simp)]

theorem affine (d : Study n) (e : Rat) (b : Bool) (v : Vector n) (hv : law v)
    (y : Surface n) :
    bias d e b v y = total (fun i => v i * bias d e b (atom i) y) := by
  let F := fun i => y b i - y (!b) i
  let c := (1-d.contamination)*total (fun i => d.nominal i*F i) - (if b then e else -e)
  have eq (u : Vector n) : bias d e b u y = c + d.contamination*total (fun i => u i*F i) := by
    have z (i : Fin n) : mix d u i*F i =
        (1-d.contamination)*(d.nominal i*F i)+d.contamination*(u i*F i) := by
      unfold mix; grind
    change total (fun i => mix d u i*F i) - _ = _
    simp only [z,plus,mult]
    unfold c
    grind
  have z (i : Fin n) : v i * bias d e b (atom i) y =
      c*v i + d.contamination*(v i*F i) := by
    rw [eq,single]; grind
  rw [eq]
  simp only [z,plus,mult,hv.2,Rat.mul_one]

theorem robustBound {d : Study n} (hd : valid d) (e : Rat) (b : Bool) (B : Rat)
    (cert : ∀ i, d.group i = true →
        ∃ r t, price d (mix d (atom i)) r ∧ price d (mix d (atom i)) t ∧
          certificate d e b i r t ≤ B)
    (v : Vector n) (y : Surface n) (hv : inGroup d v) (hy : calibrated d y) :
    bias d e b v y ≤ B := by
  rw [affine d e b v hv.1 y]
  have z : total (fun i => B*v i)=B := by rw [mult,hv.1.2,Rat.mul_one]
  refine Rat.le_trans (mono _ _ ?_) (show total (fun i => B*v i) ≤ B by rw [z]; grind)
  intro i
  cases g : d.group i with
  | false => rw [hv.2 i g]; simp
  | true =>
    obtain ⟨r,t,pr,pt,u⟩ := cert i g
    have := scale (hv.1.1 i) (Rat.le_trans (weakDual hd e b i y hy r t pr pt) u)
    grind
end Boundless.Curated.CS_H_CI_0100
#print axioms Boundless.Curated.CS_H_CI_0100.robustBound
