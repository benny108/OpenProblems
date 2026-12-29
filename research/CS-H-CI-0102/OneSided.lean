import Stopped

/- Appendix V. Each consecutive pair of entries in a world is one block.
   Each entry is itself a comparison with a minus and a plus probability.
   The rule reads every chosen side and every observed binary response.
   All probabilities and guarantees in this module are rational. -/
namespace OneSided
open Stopped

-- Fair binomial upper tail with an integer cutoff, by conditioning on
-- the first toss. Negative cutoffs and cutoffs beyond n are allowed.
def bin : Nat → Int → Rat
  | 0, j => if j ≤ 0 then 1 else 0
  | n+1, j => (bin n (j-1) + bin n j)/2

-- Fair walk with n steps remaining and distance r to the target.
def tail : Nat → Int → Rat
  | 0, r => if r ≤ 0 then 1 else 0
  | n+1, r => (tail n (r-1) + tail n (r+1))/2

def hit : Nat → Int → Rat
  | 0, r => if r ≤ 0 then 1 else 0
  | n+1, r => if r ≤ 0 then 1 else (hit n (r-1) + hit n (r+1))/2

theorem tailBin (n : Nat) (r : Int) :
    tail n r = bin n (((n:Int)+r+1)/2) := by
  induction n generalizing r with
  | zero =>
    rw [tail, bin]
    split <;> split <;> first | rfl | omega
  | succ n ih =>
    rw [tail, bin, ih, ih]
    have a : ((n:Int)+(r-1)+1)/2 = (((n+1:Nat):Int)+r+1)/2 - 1 := by omega
    have b : ((n:Int)+(r+1)+1)/2 = (((n+1:Nat):Int)+r+1)/2 := by omega
    rw [a,b]

theorem symmetry (n : Nat) (r : Int) : tail n r + tail n (1-r) = 1 := by
  induction n generalizing r with
  | zero =>
    rw [tail, tail]
    split <;> split <;> first | omega | grind
  | succ n ih =>
    have a := ih (r-1)
    have b := ih (r+1)
    rw [show 1-(r-1) = 1-r+1 by omega] at a
    rw [show 1-(r+1) = 1-r-1 by omega] at b
    rw [tail,tail]
    grind

theorem reflection (n : Nat) (r : Int) (hr : 0 ≤ r) :
    hit n r = tail n r + tail n (r+1) := by
  induction n generalizing r with
  | zero =>
    rw [hit,tail,tail,ite_eq_right (show ¬ r+1 ≤ 0 by omega)]
    grind
  | succ n ih =>
    by_cases e : r = 0
    · subst r
      rw [hit, ite_eq_left (by decide)]
      simpa using (symmetry (n+1) 0).symm
    · rw [hit,ite_eq_right (by omega),ih (r-1) (by omega),ih (r+1) (by omega),tail,tail]
      rw [show r-1+1 = r+1-1 by omega]
      grind

theorem denominator (n : Nat) (r : Int) (hr : 0 ≤ r) :
    hit n r = bin n (((n:Int)+r+1)/2) + bin n (((n:Int)+r)/2+1) := by
  rw [reflection n r hr,tailBin,tailBin]
  rw [show ((n:Int)+(r+1)+1)/2 = ((n:Int)+r)/2+1 by omega]

-- b = sum of product means and B = sum of squared totals divided by two.
def signal : World → Rat
  | a::b::w => gap a * gap b + signal w
  | _ => 0

def energy : World → Rat
  | a::b::w => (gap a + gap b)*(gap a + gap b)/2 + energy w
  | _ => 0

theorem fairStats (n : Nat) : signal ((zeros (2*n)).map center) = 0 ∧
    energy ((zeros (2*n)).map center) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega]
    change signal (center 0 :: center 0 :: (zeros (2*n)).map center) = 0 ∧
      energy (center 0 :: center 0 :: (zeros (2*n)).map center) = 0
    simp [signal,energy,exactGap,ih.1,ih.2] <;> grind

-- Splitting two centered fair comparisons produces four equally weighted
-- pairs of deterministic gaps. Two have product +1 and two have product -1.
theorem splitBlock {F : Gaps → Rat} (mid : midpoint F) (xs : Gaps) :
    F (0::0::xs) = (F (1::1::xs) + F (1::(-1)::xs) +
      F ((-1)::1::xs) + F ((-1)::(-1)::xs))/4 := by
  have a := mid [] (0::xs)
  have b := mid [1] xs
  have c := mid [-1] xs
  simp only [List.cons_append,List.nil_append] at a b c
  grind

-- j blocks have been spent and s is their product sum. A deterministic
-- step contributes x*y to signal and 1+x*y to energy. Thus energy is j+s.
def ok (tau kappa j : Rat) (s : Int) : Prop :=
  tau ≤ (s:Rat) ∧ kappa * (j+s) ≤ (s:Rat)

instance (tau kappa j : Rat) (s : Int) : Decidable (ok tau kappa j s) := by
  unfold ok; infer_instance

def cross (tau kappa : Rat) : Nat → Rat → Int → Rat
  | 0, j, s => if ok tau kappa j s then 1 else 0
  | n+1, j, s => if ok tau kappa j s then 1 else
      (cross tau kappa n (j+1) (s+1) + cross tau kappa n (j+1) (s-1))/2

-- Splitting only when the current deterministic prefix is not sufficient
-- preserves all four ordered block orientations of the raw rule.
theorem stoppedPower (tau kappa : Rat) (n : Nat) (j : Rat) (s : Int)
    (F : Gaps → Rat) (p : Rat) (mid : midpoint F)
    (nn : ∀ xs, legal xs → xs.length = 2*n → 0 ≤ F xs)
    (pw : ∀ xs, legal xs → xs.length = 2*n →
      tau ≤ (s:Rat) + signal (xs.map center) →
      kappa * (j+s+energy (xs.map center)) ≤ (s:Rat) + signal (xs.map center) →
      p ≤ F xs) :
    cross tau kappa n j s * p ≤ F (zeros (2*n)) := by
  induction n generalizing j s F with
  | zero =>
    by_cases h : ok tau kappa j s
    · rw [cross,ite_eq_left h]
      unfold ok at h
      have b := pw [] (by simp [legal]) rfl (by simp [signal] <;> grind)
        (by simp [signal,energy] <;> grind)
      change 1*p ≤ F []
      grind
    · have b := nn [] (by simp [legal]) rfl
      simp [cross,h,zeros] <;> grind
  | succ n ih =>
    by_cases h : ok tau kappa j s
    · rw [cross,ite_eq_left h]
      unfold ok at h
      have m := fairStats (n+1)
      have b := pw _ (legalZeros (2*(n+1))) (by simp [zeros])
        (by rw [m.1]; grind) (by rw [m.1,m.2]; grind)
      grind
    have step (x y : Int) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
        cross tau kappa n (j+1) (s+x*y)*p ≤ F (x::y::zeros (2*n)) := by
      have lex := show -1 ≤ x ∧ x ≤ 1 by omega
      have ley := show -1 ≤ y ∧ y ≤ 1 by omega
      apply ih (j+1) (s+x*y) (fun xs => F (x::y::xs)) (shift (shift mid x) y)
      · intro xs v len
        exact nn _ (addGap lex (addGap ley v)) (by simp only [List.length_cons]; omega)
      · intro xs v len sig en
        apply pw _ (addGap lex (addGap ley v)) (by simp only [List.length_cons]; omega)
        · simp only [List.map_cons,signal,exactGap,Rat.intCast_add,Rat.intCast_mul] at sig ⊢
          grind
        · simp only [List.map_cons,signal,energy,exactGap]
          have e : ((x:Rat)+y)*((x:Rat)+y)/2 = 1+(x:Rat)*y := by
            rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
              simp only [Rat.intCast_neg,Rat.intCast_one] <;> grind
          rw [e]
          simp only [Rat.intCast_add,Rat.intCast_mul] at en
          grind
    have pp := step 1 1 (.inl rfl) (.inl rfl)
    have pm := step 1 (-1) (.inl rfl) (.inr rfl)
    have mp := step (-1) 1 (.inr rfl) (.inl rfl)
    have mm := step (-1) (-1) (.inr rfl) (.inr rfl)
    simp only [Int.one_mul, Int.mul_one, Int.neg_mul, Int.neg_neg,
      ← Int.sub_eq_add_neg] at pp pm mp mm
    rw [cross,ite_eq_right h,show 2*(n+1) = 2*n+2 by omega]
    change _ ≤ F (0::0::zeros (2*n))
    rw [splitBlock mid]
    grind

def allowed (n : Nat) (w : World) : Prop :=
  w.length = 2*n ∧ ∀ a ∈ w, valid a

def nullLaw (n : Nat) (w : World) : Prop :=
  allowed n w ∧ ∀ a ∈ w, gap a = 0

def alternative (n : Nat) (tau kappa : Rat) (w : World) : Prop :=
  allowed n w ∧ tau ≤ signal w ∧ kappa * energy w ≤ signal w

theorem fairNull (n : Nat) : nullLaw n ((zeros (2*n)).map center) := by
  refine ⟨⟨by simp [zeros], validWorld (legalZeros _)⟩,?_⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have e : x = 0 := List.eq_of_mem_replicate hx
  simp [exactGap,e]

theorem adaptiveBound (n : Nat) (tau kappa alpha p : Rat)
    (f : Rule) (rule : randomRule f)
    (size : ∀ w, nullLaw n w → reject w f ≤ alpha)
    (power : ∀ w, alternative n tau kappa w → p ≤ reject w f) :
    cross tau kappa n 0 0 * p ≤ alpha := by
  apply Rat.le_trans _ (size _ (fairNull n))
  apply stoppedPower tau kappa n 0 0 (prob f) p (rawMid f) (fun xs v _ => nonneg rule xs v)
  intro xs v len sig en
  apply power
  refine ⟨⟨by simpa using len, validWorld v⟩,?_,?_⟩
  · simp only [Rat.intCast_zero] at sig; grind
  · simp only [Rat.intCast_zero] at en; grind

theorem hitLower (n : Nat) (r : Int) : 0 ≤ hit n r := by
  induction n generalizing r with
  | zero => rw [hit]; split <;> grind
  | succ n ih =>
    have a := ih (r-1)
    have b := ih (r+1)
    rw [hit]; split <;> grind

theorem hitUpper (n : Nat) (r : Int) : hit n r ≤ 1 := by
  induction n generalizing r with
  | zero => rw [hit]; split <;> grind
  | succ n ih =>
    have a := ih (r-1)
    have b := ih (r+1)
    rw [hit]; split <;> grind

-- If reaching r is sufficient at the deadline, it is also sufficient
-- at every earlier step. The moving boundary can only help.
theorem earlier (tau kappa : Rat) (n : Nat) (j : Rat) (r s : Int)
    (hr : s ≤ r) (ht : tau ≤ (r:Rat)) (hk : 0 ≤ kappa)
    (budget : kappa * (j+(n:Rat)+r) ≤ (r:Rat)) :
    hit n (r-s) ≤ cross tau kappa n j s := by
  induction n generalizing s j with
  | zero =>
    rw [hit,cross]
    by_cases h : r = s
    · subst s
      have h : ok tau kappa j r := by
        unfold ok
        grind
      rw [ite_eq_left h]
      split <;> grind
    · rw [ite_eq_right (show ¬r-s ≤ 0 by omega)]
      split <;> grind
  | succ n ih =>
    by_cases stop : ok tau kappa j s
    · have e : cross tau kappa (n+1) j s = 1 := by simp [cross,stop]
      rw [e]; exact hitUpper _ _
    have lt : s < r := by
      suffices s ≠ r by omega
      intro e
      subst s
      have := Rat.mul_nonneg hk (show 0 ≤ ((n+1:Nat):Rat) from Rat.natCast_nonneg)
      unfold ok at stop
      grind
    have bd : kappa * (j+1+(n:Rat)+r) ≤ (r:Rat) := by
      simp only [Rat.natCast_add] at budget
      grind
    have a := ih (j+1) (s+1) (by omega) bd
    have b := ih (j+1) (s-1) (by omega) bd
    rw [show r-(s+1) = r-s-1 by omega] at a
    rw [show r-(s-1) = r-s+1 by omega] at b
    rw [hit,ite_eq_right (by omega),cross,ite_eq_right stop]
    grind

-- tau and kappa are the actual parameters in b >= max(tau, kappa B).
-- r >= kappa*(n+r) avoids division and square roots in the certificate.
theorem rawBound (n : Nat) (r : Int) (tau kappa alpha p : Rat)
    (hr : 0 ≤ r) (ht : tau ≤ (r:Rat)) (hk : 0 ≤ kappa)
    (budget : kappa * ((n:Rat)+r) ≤ (r:Rat))
    (f : Rule) (rule : randomRule f)
    (size : ∀ w, nullLaw n w → reject w f ≤ alpha)
    (power : ∀ w, alternative n tau kappa w → p ≤ reject w f) :
    (bin n (((n:Int)+r+1)/2) + bin n (((n:Int)+r)/2+1)) * p ≤ alpha := by
  rw [← denominator n r hr]
  have e := earlier tau kappa n 0 r 0 hr ht hk (by grind)
  rw [Int.sub_zero] at e
  by_cases pos : 0 ≤ p
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right e pos)
      (adaptiveBound n tau kappa alpha p f rule size power)
  · have nn := nonneg rule _ (legalZeros (2*n))
    have sz := size _ (fairNull n)
    unfold prob at nn
    have hi := hitLower n r
    have := Rat.mul_nonneg hi (show 0 ≤ -p by grind)
    grind

theorem exampleBound (p : Rat) (f : Rule) (rule : randomRule f)
    (size : ∀ w, nullLaw 10000 w → reject w f ≤ 1/20)
    (power : ∀ w, alternative 10000 100 (1/100) w → p ≤ reject w f) :
    (bin 10000 5051 + bin 10000 5052) * p ≤ 1/20 :=
  rawBound 10000 102 100 (1/100) (1/20) p (by decide) (by decide)
    (by grind) (by grind) f rule size power

#print axioms tailBin
#print axioms symmetry
#print axioms reflection
#print axioms denominator
#print axioms splitBlock
#print axioms stoppedPower
#print axioms fairNull
#print axioms adaptiveBound
#print axioms earlier
#print axioms rawBound
#print axioms exampleBound
end OneSided
