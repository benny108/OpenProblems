import Full

/- A bounded-effect null on the randomized panel. No common sign under the null.
   The panel representation is only an index for matched pairs in this extension.
   The effect caps may be supplied from an external metric and a fixed slope. -/
namespace Boundless.Curated.CS_H_CI_0102.Robust
variable {n : Nat} (d : Panel n) (p : World) (u : Fin n → Rat)

def near := ∀ i, -u i ≤ effect d p i ∧ effect d p i ≤ u i
def capEdge (i j : Fin n) := d.gap i*d.gap j*u i*u j
def budget := pairs d (capEdge d u)
theorem capNonneg (h : near d p u) (i : Fin n) : 0 ≤ u i := by
  have := h i
  grind
theorem dom (h : near d p u) (i j : Fin n) :
    center d p i j ≤ capEdge d u i j := by
  have a := h i
  have b := h j
  have c := Rat.mul_nonneg (show 0 ≤ u i-effect d p i by grind)
    (show 0 ≤ u j+effect d p j by grind)
  have e := Rat.mul_nonneg (show 0 ≤ u i+effect d p i by grind)
    (show 0 ≤ u j-effect d p j by grind)
  have f := (d.signal i).1
  have g := (d.signal j).1
  have w := Rat.mul_nonneg (show 0 ≤ d.gap i by grind) (show 0 ≤ d.gap j by grind)
  have := Rat.mul_le_mul_of_nonneg_left
    (show effect d p i*effect d p j ≤ u i*u j by grind) w
  unfold center capEdge
  grind
theorem capPos (hu : ∀ i, 0 ≤ u i) (i j : Fin n) : 0 ≤ capEdge d u i j := by
  have f := (d.signal i).1
  have g := (d.signal j).1
  exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (by grind) (by grind)) (hu i)) (hu j)

def triple (d : Panel n) (u : Fin n → Rat) (i j l : Fin n) :=
  if d.block j = d.block i then
    if adjacent d j l then d.gap i^2 * capEdge d u j l else 0
  else 0

theorem tripleBound (d : Panel n) (u : Fin n → Rat) (big : 4096 ≤ information d)
    (pos : ∀ j l, adjacent d j l → 0 ≤ capEdge d u j l) :
    total (fun i => total (fun j => total (fun l => triple d u i j l))) ≤
      (information d/40)*(2*budget d u) := by
  have sym (i j) : capEdge d u i j = capEdge d u j i := by unfold capEdge; grind
  change _ ≤ (information d/40)*(2*pairs d (capEdge d u))
  rw [← doublePairs d _ sym,totalSwap (fun i j => total (fun l => triple d u i j l))]
  unfold ordered
  rw [← totalScale]
  apply totalLe
  intro j
  rw [totalSwap (fun i l => triple d u i j l),← totalScale]
  apply totalLe
  intro l
  by_cases h : adjacent d j l
  · have e : (fun i => triple d u i j l) =
        fun i => capEdge d u j l*(if d.block j = d.block i then d.gap i^2 else 0) := by
      funext i
      unfold triple
      grind
    rw [e,totalScale,ite_eq_left_of_eq_true _ _ (eq_true h),Rat.mul_comm]
    exact Rat.mul_le_mul_of_nonneg_right (blockBound d big (d.block j)) (pos j l h)
  · simp [triple,h,totalNil]

def positive := ∀ j l, adjacent d j l → 0 ≤ capEdge d u j l
def charge (i j l : Fin n) :=
  (if j = l then diagW d i j else 0) + triple d u i j l
def firstHit (i j k l : Fin n) :=
  (if i = k then charge d u i j l else 0) + (if j = k then charge d u j i l else 0)

theorem triplePos (pos : positive d u) (i j l : Fin n) : 0 ≤ triple d u i j l := by
  unfold triple
  split
  · split
    · next h => exact Rat.mul_nonneg (sqPos _) (pos _ _ h)
    · exact Rat.le_refl
  · exact Rat.le_refl

theorem chargePos (pos : positive d u) (i j l : Fin n) : 0 ≤ charge d u i j l := by
  have a : 0 ≤ diagW d i j := sqPos _
  have b := triplePos d u pos i j l
  unfold charge
  grind

theorem hitPos (pos : positive d u) (i j k l : Fin n) : 0 ≤ firstHit d u i j k l := by
  have a := chargePos d u pos i j l
  have b := chargePos d u pos j i l
  unfold firstHit
  grind

theorem chargeBound (hnear : near d p u) (hv : valid p) (pos : positive d u) (i j l : Fin n)
    (ij : adjacent d i j) (il : adjacent d i l) :
    cov d p i j i l ≤ charge d u i j l := by
  unfold charge
  by_cases h : j = l
  · subst l
    rw [covSelf]
    have := sqPos (center d p i j)
    have := triplePos d u pos i j j
    unfold diagW
    grind
  have a : adjacent d j l := ⟨h,ij.2.symm.trans il.2⟩
  have q := dom d p u hnear j l
  have x := hv (d.text i true)
  have y := hv (d.text i false)
  unfold prob at x y
  have lo : 0 ≤ 1-effect d p i := by unfold effect; grind
  have hi : 0 ≤ 1+effect d p i := by unfold effect; grind
  have c := Rat.mul_nonneg lo hi
  have r := Rat.mul_le_mul_of_nonneg_left q (show 0 ≤ 1-effect d p i^2 by grind)
  have b := Rat.mul_nonneg (sqPos (effect d p i)) (pos j l a)
  have z := Rat.mul_le_mul_of_nonneg_left
    (show (1-effect d p i^2)*center d p j l ≤ capEdge d u j l by grind) (sqPos (d.gap i))
  rw [covShared d p i j l h]
  simp only [triple,ij.2.symm,a,h,ite_false,ite_true,Rat.zero_add]
  grind

theorem hitBound (hnear : near d p u) (hv : valid p) (pos : positive d u) (i j k l : Fin n)
    (ij : adjacent d i j) (kl : adjacent d k l) (eq : i = k ∨ j = k) :
    cov d p i j k l ≤ firstHit d u i j k l := by
  unfold firstHit
  rcases eq with rfl | rfl
  · have := chargeBound d p u hnear hv pos i j l ij kl
    have := chargePos d u pos j i l
    grind
  · rw [covLeft]
    have := chargeBound d p u hnear hv pos j i l ⟨ij.1.symm,ij.2.symm⟩ kl
    have := chargePos d u pos i j l
    grind

theorem eachBound (hnear : near d p u) (hv : valid p) (pos : positive d u) (i j k l : Fin n) (ij : adjacent d i j) :
    (if adjacent d k l then cov d p i j k l else 0) ≤
      firstHit d u i j k l + firstHit d u i j l k := by
  have a := hitPos d u pos i j k l
  have b := hitPos d u pos i j l k
  split
  · next kl =>
      by_cases h : i = k ∨ j = k
      · have := hitBound d p u hnear hv pos i j k l ij kl h
        grind
      by_cases hul : i = l ∨ j = l
      · rw [covRight]
        have := hitBound d p u hnear hv pos i j l k ij ⟨kl.1.symm,kl.2.symm⟩ hul
        grind
      rw [covDisjoint d p i j k l ij.1 (by grind) (by grind) (by grind) (by grind) kl.1]
      grind
  · grind

def row (i j : Fin n) := total (triple d u i j)
theorem hitTotal (i j : Fin n) :
    total (fun k => total (firstHit d u i j k)) =
      2*diagW d i j + (row d u i j + row d u j i) := by
  rw [totalSwap (firstHit d u i j)]
  have e (l : Fin n) : total (fun k => firstHit d u i j k l) =
      charge d u i j l + charge d u j i l := by
    unfold firstHit
    rw [totalAdd,pick i (fun _ => charge d u i j l),pick j (fun _ => charge d u j i l)]
  simp only [e,totalAdd,charge]
  rw [pick j (fun _ => diagW d i j),pick i (fun _ => diagW d j i)]
  have h : diagW d j i = diagW d i j := by unfold diagW; grind
  unfold row
  grind

theorem rowBound (hnear : near d p u) (hv : valid p) (pos : positive d u) (i j : Fin n) (ij : adjacent d i j) :
    pairs d (cov d p i j) ≤ 2*diagW d i j + (row d u i j + row d u j i) := by
  have h : ordered d (cov d p i j) ≤
      total (fun k => total (fun l => firstHit d u i j k l + firstHit d u i j l k)) := by
    apply totalLe
    intro k
    exact totalLe _ _ (fun l => eachBound d p u hnear hv pos i j k l ij)
  rw [doublePairs d _ (covRight d p i j)] at h
  simp only [totalAdd] at h
  rw [← totalSwap (firstHit d u i j),hitTotal] at h
  grind

theorem varianceBound (hnear : near d p u) (hv : valid p) (big : 4096 ≤ information d) (pos : positive d u) :
    E d p (fun z => (score d z)^2) - (mu d p)^2 ≤
    2*information d + (information d/40)*(2*budget d u) := by
  rw [variancePairs]
  apply Rat.le_trans (pairsLe d _ _ (rowBound d p u hnear hv pos))
  rw [pairsAdd,pairsScale,bothRows]
  have a : ordered d (row d u) ≤ total (fun i => total (row d u i)) := by
    apply totalLe
    intro i
    apply totalLe
    intro j
    have v : 0 ≤ row d u i j := by
      rw [← totalNil n]
      exact totalLe _ _ (triplePos d u pos i j)
    split <;> grind
  have b := Rat.le_trans a (tripleBound d u big pos)
  change 2*information d + ordered d (row d u) ≤ _
  grind

theorem concentration (v : valid p) (big : 4096 ≤ information d) (hnear : near d p u) (pos : positive d u)
    (f : Bits n → Rat) (r : Rat)
    (pt : ∀ z, r^2 * f z ≤ 4*(score d z - mu d p)^2) :
    r^2 * E d p f ≤ 8*information d + information d*budget d u/5 := by
  have a := eLe d p v _ _ pt
  have b := varianceBound d p u hnear v big pos
  have e : (fun z => (score d z - mu d p)^2) =
      fun z => (score d z)^2 + ((-2*mu d p)*score d z + (mu d p)^2*1) := by
    funext z; grind
  rw [eScale,eScale,e,eAdd,eAdd,eScale,eScale,eOne,meanScore] at a
  grind


theorem size (big : 4096 ≤ information d) (small : budget d u ≤ information d/8)
    (v : valid p) (h : near d p u) : reject d p (quadratic d) ≤ 23/480 := by
  have pos : positive d u := fun i j _ => capPos d u (capNonneg d p u h) i j
  have m : mu d p ≤ budget d u := pairsLe d _ _ (fun i j _ => dom d p u h i j)
  rw [testLaw]
  apply cancelSq (3*information d/4) _ _ (by grind)
  apply Rat.le_trans (concentration d p u v big h pos (indicator d) (3*information d/4) ?_)
  · have a := Rat.mul_le_mul_of_nonneg_left big (show 0 ≤ information d by grind)
    have b := Rat.mul_le_mul_of_nonneg_left small (show 0 ≤ information d by grind)
    grind
  intro z
  unfold indicator
  split
  · have := Rat.mul_nonneg (show 0 ≤ 2*(score d z-mu d p)-3*information d/4 by grind)
        (show 0 ≤ 2*(score d z-mu d p)+3*information d/4 by grind)
    grind
  · have := sqPos (score d z-mu d p)
    grind
theorem improvedMiss (big : 4096 ≤ information d) (v : valid p) (h : alternative d false p) :
    1-reject d p (quadratic d) ≤ 517/2560 := by
  have m := signalMean d p h
  rw [meanScore] at m
  let f := fun z => 1 + (-1)*indicator d z
  have e : E d p f = 1-reject d p (quadratic d) := by
    unfold f
    rw [eAdd,eOne,eScale,testLaw]
    grind
  rw [← e]
  apply cancelSq (mu d p) _ _ (by grind)
  apply Rat.le_trans (Boundless.Curated.CS_H_CI_0102.concentration d p v big (signalPositive d p h) f (mu d p) ?_)
  · have a := Rat.mul_le_mul_of_nonneg_left big (show 0 ≤ information d by grind)
    have b := Rat.mul_le_mul_of_nonneg_left m (show 0 ≤ information d by grind)
    have c := Rat.mul_le_mul_of_nonneg_left m (show 0 ≤ mu d p by grind)
    grind
  intro z
  unfold f indicator
  split
  · have := sqPos (score d z - mu d p)
    grind
  · next a =>
      have := Rat.mul_nonneg (show 0 ≤ mu d p - 2*score d z by grind)
        (show 0 ≤ 3*mu d p - 2*score d z by grind)
      grind


theorem robust (big : 4096 ≤ information d) (small : budget d u ≤ information d/8) :
    legal (quadratic d) ∧
    (∀ w, valid w → near d w u → reject d w (quadratic d) ≤ 23/480) ∧
    (∀ w, valid w → alternative d false w → 1-reject d w (quadratic d) ≤ 517/2560) ∧
    (23/480 : Rat) + 517/2560 < 1/4 := by
  refine ⟨?_, fun w => size d w u big small, fun w => improvedMiss d w big, by grind⟩
  intro x y
  unfold quadratic prob
  dsimp
  split <;> grind

def slopeCap (L : Rat) (eps : Fin n → Rat) (i : Fin n) := min 1 (L * eps i)

theorem slopeTest (L : Rat) (eps : Fin n → Rat)
    (big : 4096 ≤ information d) (small : budget d (slopeCap L eps) ≤ information d/8) :
    ∃ a b : Rat, legal (quadratic d) ∧
    (∀ w, valid w → (∀ i, -(L * eps i) ≤ effect d w i ∧ effect d w i ≤ L * eps i) →
        reject d w (quadratic d) ≤ a) ∧
    (∀ w, valid w → alternative d false w → 1-reject d w (quadratic d) ≤ b) ∧ a+b < 1/4 := by
  obtain ⟨hl,hs,hm,hr⟩ := robust d (slopeCap L eps) big small
  refine ⟨23/480,517/2560,hl,?_,hm,hr⟩
  intro w v h
  apply hs w v
  intro i
  have t := h i
  have x := v (d.text i true)
  have y := v (d.text i false)
  unfold prob at x y
  unfold effect at t
  unfold slopeCap effect
  grind

theorem weakNear (hu : ∀ i, 0 ≤ u i) (small : information d ≤ 1/16)
    (t : Test n) (a b : Rat) (legalT : legal t)
    (sizeT : ∀ w, valid w → near d w u → reject d w t ≤ a)
    (missT : ∀ w, valid w → alternative d false w → 1-reject d w t ≤ b) :
    3/4 ≤ a+b := by
  apply weakSignal d small t a b
  refine ⟨legalT,?_,missT⟩
  intro w v suff
  apply sizeT w v
  intro i
  rw [(factor d w).mp suff i]
  have := hu i
  grind

#print axioms robust
#print axioms slopeTest
#print axioms weakNear
end Boundless.Curated.CS_H_CI_0102.Robust
