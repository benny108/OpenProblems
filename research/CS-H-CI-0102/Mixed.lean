import Init

/- Appendix R. Independent fair assignments, binary labels with arbitrary
   baselines, and the deterministic quadratic threshold. All entries are
   rational. The risk certificate uses a second moment, without exponentials. -/
namespace Mixed

theorem sq (a : Rat) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  have k : 0 ≤ -a := by grind
  have := Rat.mul_nonneg k k
  grind

structure Pair where
  minus : Rat
  plus : Rat
  lm : 0 ≤ minus
  um : minus ≤ 1
  lp : 0 ≤ plus
  up : plus ≤ 1

def theta (p : Pair) := p.plus - p.minus
def coin (t a b : Rat) := ((1+t)*a+(1-t)*b)/2

-- q is the running signed sum. On the minus side a positive label
-- decrements q. On the plus side a positive label increments it.
def walk : List Pair → Rat → (Rat → Rat) → Rat
  | [], q, f => f q
  | p::ps, q, f =>
    ((1-p.minus)*walk ps (q+1) f + p.minus*walk ps (q-1) f +
     (1-p.plus)*walk ps (q-1) f + p.plus*walk ps (q+1) f)/2

theorem step (p : Pair) (ps : List Pair) (q : Rat) (f : Rat → Rat) :
    walk (p::ps) q f = coin (theta p) (walk ps (q+1) f) (walk ps (q-1) f) := by
  rw [walk]; unfold coin theta; grind

theorem valid (p : Pair) : -1 ≤ theta p ∧ theta p ≤ 1 := by
  have := p.lp
  have := p.up
  have := p.lm
  have := p.um
  unfold theta
  grind

theorem monoCoin (p : Pair) {a b c d : Rat} (l : a ≤ c) (r : b ≤ d) :
    coin (theta p) a b ≤ coin (theta p) c d := by
  have := valid p
  have := Rat.mul_le_mul_of_nonneg_left l (show 0 ≤ 1+theta p by grind)
  have := Rat.mul_le_mul_of_nonneg_left r (show 0 ≤ 1-theta p by grind)
  unfold coin; grind

theorem monoWalk (ps : List Pair) (q : Rat) (f g : Rat → Rat) (h : ∀ z, f z ≤ g z) :
    walk ps q f ≤ walk ps q g := by
  induction ps generalizing q with
  | nil => exact h q
  | cons p ps ih => rw [step,step]; exact monoCoin p (ih _) (ih _)

def total {α} (f : α → Rat) : List α → Rat
  | [] => 0
  | a::as' => f a + total f as'

def count (ps : List Pair) : Rat := ps.length
def drift := total theta
def energy := total (fun p => theta p * theta p)
def pred (ps : List Pair) (q : Rat) :=
  (q+drift ps)*(q+drift ps)+count ps-energy ps
def varCap (n a : Rat) := 2*n*(n+1)+4*n*a*a

theorem sizeStep (p : Pair) (ps : List Pair) :
    count (p::ps) = count ps + 1 := by simp [count,Rat.natCast_add]

theorem mean (ps : List Pair) (q c b : Rat) :
    walk ps q (fun z => c*(z*z)+b) = c*pred ps q+b := by
  induction ps generalizing q with
  | nil => simp [walk,pred,drift,total,energy,count]; grind
  | cons p ps ih =>
    rw [step,ih,ih]
    simp only [pred,drift,energy,total,sizeStep,coin]; grind

-- The difference between conditional means is 4z. The variance from
-- the current toss is 4(1-t²)z². The remaining variance bound grows
-- by 4n(1-t²) after averaging over the toss.
theorem varStep (n z t : Rat) (hn : 0 ≤ n) :
    coin t (varCap n (z+1)) (varCap n (z-1)) + 4*(1-t*t)*z*z ≤
      varCap (n+1) (z+t) := by
  have := sq (t*z+1)
  have := sq t
  have := Rat.mul_nonneg hn (sq t)
  unfold coin varCap
  grind

def cost (c b k z : Rat) := (c*z+b)*(c*z+b)+k

theorem split (n z t c b k r : Rat) :
    coin t (cost c b (k+c*c*varCap n (z+1)) ((z+1)*(z+1)+r))
      (cost c b (k+c*c*varCap n (z-1)) ((z-1)*(z-1)+r)) =
    cost c b (k+c*c*(coin t (varCap n (z+1)) (varCap n (z-1)) +
      4*(1-t*t)*z*z)) ((z+t)*(z+t)+(r+1-t*t)) := by
  unfold coin cost
  grind

theorem moment (ps : List Pair) (q c b k : Rat) :
    walk ps q (fun z => cost c b k (z*z)) ≤
    cost c b (k+c*c*varCap (count ps) (q+drift ps)) (pred ps q) := by
  induction ps generalizing q with
  | nil =>
    simp only [walk,pred,drift,total,energy,count,List.length_nil,varCap,cost]
    grind
  | cons p ps ih =>
    rw [step]
    apply Rat.le_trans (monoCoin p (ih (q+1)) (ih (q-1)))
    let z := q+drift ps
    have ep : q+1+drift ps = z+1 := by unfold z; grind
    have em : q-1+drift ps = z-1 := by unfold z; grind
    have en : q+drift (p::ps) = z+theta p := by unfold z drift; rw [total]; grind
    have hp : pred ps (q+1) = (z+1)*(z+1)+(count ps-energy ps) := by
      unfold pred; rw [ep]; grind
    have hm : pred ps (q-1) = (z-1)*(z-1)+(count ps-energy ps) := by
      unfold pred; rw [em]; grind
    have h : pred (p::ps) q =
        (z+theta p)*(z+theta p)+(count ps-energy ps+1-theta p*theta p) := by
      unfold pred; rw [en,sizeStep]; unfold energy; rw [total]; grind
    rw [hp,hm,h,ep,em,en,sizeStep,split]
    have := Rat.mul_le_mul_of_nonneg_left
      (varStep (count ps) z (theta p) (by unfold count; grind)) (sq c)
    unfold cost; grind

-- x = d²/n is a fixed design parameter. The weights and threshold only
-- use list lengths, x and the common margin parameter.
structure Group where
  ps : List Pair
  x : Rat
  size : 2 ≤ count ps
  pos : 0 < x

abbrev Panel := List Group
def w (g : Group) := g.x / (1+g.x)
def c (g : Group) := w g / count g.ps
def target (g : Group) := w g * g.x
def signal (g : Group) := c g * (drift g.ps * drift g.ps)
def penalty (g : Group) := c g * energy g.ps
def score (g : Group) (s : Rat) := c g * (s*s - count g.ps)
def H := total target
def M := total signal
def V := total penalty
def mu (gs : Panel) := M gs - V gs
def rough (gs : Panel) := 3*H gs + 4*M gs

theorem wFacts (g : Group) : 0 < w g ∧ w g ≤ 1 ∧ w g*w g ≤ target g ∧
    c g*count g.ps = w g ∧ 0 ≤ c g := by
  have h := g.pos
  have s := g.size
  have p : 0 < 1+g.x := by grind
  have e : w g*(1+g.x) = g.x := Rat.div_mul_cancel (by grind)
  have a : 0 < w g := by
    apply Classical.byContradiction; intro ha
    have u : w g ≤ 0 := by grind
    have := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ 1+g.x by grind)
    grind
  have b := Rat.mul_nonneg (show 0 ≤ w g by grind) (show 0 ≤ g.x by grind)
  have d : w g ≤ g.x := by grind
  have := Rat.mul_le_mul_of_nonneg_left d (show 0 ≤ w g by grind)
  have u : w g ≤ 1 := by apply Rat.le_of_mul_le_mul_left _ p; grind
  exact ⟨a,u,this,Rat.div_mul_cancel (by grind),
    by apply Rat.le_of_mul_le_mul_left _ (show 0 < count g.ps by grind)
       have z : c g*count g.ps = w g := Rat.div_mul_cancel (by grind)
       grind⟩

theorem varGroup (g : Group) :
    c g*c g*varCap (count g.ps) (drift g.ps) ≤ 3*target g + 4*signal g := by
  obtain ⟨a,b,d,e,f⟩ := wFacts g
  have n := g.size
  have j := Rat.mul_nonneg (show 0 ≤ count g.ps by grind) (show 0 ≤ count g.ps-2 by grind)
  have l := Rat.mul_le_mul_of_nonneg_left
    (show 2*count g.ps*(count g.ps+1) ≤ 3*count g.ps*count g.ps by grind) (sq (c g))
  have z := Rat.mul_le_mul_of_nonneg_right b
    (Rat.mul_nonneg f (sq (drift g.ps)))
  have e' : c g*c g*(3*count g.ps*count g.ps) = 3*(w g*w g) := by rw [← e]; grind
  have t : c g*c g*(4*count g.ps*drift g.ps*drift g.ps) =
    4*(w g * signal g) := by rw [← e]; unfold signal; grind
  change w g * signal g ≤ 1 * signal g at z
  unfold varCap
  grind

def law : Panel → (Rat → Rat) → Rat
  | [], f => f 0
  | g::gs, f => walk g.ps 0 (fun s => law gs (fun t => f (score g s + t)))

theorem meanPanel (gs : Panel) (b : Rat) :
    law gs (fun z => z+b) = mu gs+b := by
  induction gs generalizing b with
  | nil => simp only [law,mu,M,V,total]; grind
  | cons g gs ih =>
    have eq (s : Rat) :
        law gs (fun t => score g s+t+b) =
        c g*(s*s)+(mu gs+b-c g*count g.ps) := by
      have a (t : Rat) : score g s+t+b = t+(score g s+b) := by grind
      rw [funext a,ih]; unfold score; grind
    rw [law,funext eq,mean]
    simp only [mu,M,V,total,signal,penalty,pred]
    grind

theorem momentPanel (gs : Panel) (b k : Rat) :
    law gs (fun z => (z+b)*(z+b)+k) ≤ (mu gs+b)*(mu gs+b)+k+rough gs := by
  induction gs generalizing b k with
  | nil => simp only [law,mu,M,V,rough,H,total]; grind
  | cons g gs ih =>
    let r := mu gs+b-c g*count g.ps
    have eq (s : Rat) : law gs (fun t => (score g s+t+b)*(score g s+t+b)+k) ≤
        cost (c g) r (k+rough gs) (s*s) := by
      have a (t : Rat) : score g s+t+b = t+(score g s+b) := by grind
      simp only [a]
      apply Rat.le_trans (ih (score g s+b) k)
      unfold cost r score; grind
    rw [law]
    apply Rat.le_trans (monoWalk _ _ _ _ eq)
    apply Rat.le_trans (moment _ _ _ _ _)
    have u : c g*pred g.ps 0+r = mu (g::gs)+b := by
      simp only [r,pred,mu,M,V,total,signal,penalty]; grind
    have v : rough (g::gs) = rough gs+3*target g+4*signal g := by
      simp only [rough,H,M,total]; grind
    have := varGroup g
    unfold cost
    rw [u,v]
    simp only [Rat.zero_add]
    grind

theorem linearWalk (ps : List Pair) (q a : Rat) (f : Rat → Rat) :
    walk ps q (fun s => a*f s) = a * walk ps q f := by
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih => rw [step,step,ih,ih]; unfold coin; grind

theorem linearLaw (gs : Panel) (a : Rat) (f : Rat → Rat) :
    law gs (fun s => a*f s) = a * law gs f := by
  induction gs generalizing f with
  | nil => rfl
  | cons g gs ih => simp only [law,ih,linearWalk]

theorem monoLaw (gs : Panel) (f g : Rat → Rat) (h : ∀ s, f s ≤ g s) :
    law gs f ≤ law gs g := by
  induction gs generalizing f g with
  | nil => exact h 0
  | cons r gs ih =>
    rw [law,law]
    apply monoWalk
    exact fun s => ih _ _ (fun t => h _)

theorem tail (gs : Panel) (err : Rat → Rat) (a : Rat)
    (h : ∀ z, a*a*err z ≤ (z-mu gs)*(z-mu gs)) :
    a*a*law gs err ≤ rough gs := by
  rw [← linearLaw]
  have m := momentPanel gs (-mu gs) 0
  apply Rat.le_trans (monoLaw gs _ (fun z => (z+ -mu gs)*(z+ -mu gs)+0)
    (fun z => by have := h z; grind))
  grind

theorem nonneg (gs : Panel) :
    0 ≤ H gs ∧ 0 ≤ M gs ∧ 0 ≤ V gs := by
  induction gs with
  | nil => simp [H,M,V,total]
  | cons g gs ih =>
    obtain ⟨a,_,_,_,f⟩ := wFacts g
    have h := Rat.mul_pos a g.pos
    have m := Rat.mul_nonneg f (sq (drift g.ps))
    have en (ps : List Pair) : 0 ≤ energy ps := by
      unfold energy
      induction ps with
      | nil => simp [total]
      | cons p ps ih => have := sq (theta p); rw [total]; grind
    have v := Rat.mul_nonneg f (en g.ps)
    change 0 ≤ H gs ∧ 0 ≤ M gs ∧ 0 ≤ V gs at ih
    change 0 ≤ w g*g.x+H gs ∧ 0 ≤ c g*(drift g.ps*drift g.ps)+M gs ∧
      0 ≤ c g*energy g.ps+V gs
    grind

def threshold (gs : Panel) (k : Rat) := 3*k*H gs/4
def reject (gs : Panel) (k : Rat) (z : Rat) : Rat :=
  if threshold gs k ≤ z then 1 else 0
def falseAlarm (gs : Panel) (k : Rat) := law gs (reject gs k)
def miss (gs : Panel) (k : Rat) := law gs (fun z => 1 - reject gs k z)

theorem nullError (gs : Panel) (k : Rat) (hk : 0 < k) (u : k ≤ 1/2)
    (big : 0 < H gs) (h : M gs ≤ k*H gs/2) :
    k*k*H gs*falseAlarm gs k ≤ 64 := by
  have a := Rat.mul_pos hk big
  have b := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ H gs by grind)
  have v := (nonneg gs).2.2
  have e (z : Rat) :
      (k*H gs/4)*(k*H gs/4)*reject gs k z ≤ (z-mu gs)*(z-mu gs) := by
    unfold reject threshold mu
    split
    · have := Rat.mul_nonneg (show 0 ≤ z-(M gs-V gs)-k*H gs/4 by grind)
        (show 0 ≤ z-(M gs-V gs)+k*H gs/4 by grind)
      grind
    · have := sq (z-(M gs-V gs)); grind
  have t := tail gs _ _ e
  unfold rough at t
  unfold falseAlarm
  apply Rat.le_of_mul_le_mul_left _ big
  grind

theorem altError (gs : Panel) (k : Rat) (hk : 0 < k)
    (big : 0 < H gs) (h : k*H gs ≤ mu gs) (v : k*M gs ≤ mu gs) :
    k*k*H gs*miss gs k ≤ 112 := by
  have pick : ∃ a, H gs ≤ a ∧ M gs ≤ a ∧ k*a ≤ mu gs := by
    by_cases e : H gs ≤ M gs
    · exact ⟨M gs,e,by grind,v⟩
    · exact ⟨H gs,by grind,by grind,h⟩
  obtain ⟨a,i,j,d⟩ := pick
  have pa : 0 < a := by grind
  have l := Rat.mul_pos hk pa
  have g := Rat.mul_le_mul_of_nonneg_left i (show 0 ≤ k by grind)
  have e (z : Rat) : (k*a/4)*(k*a/4)*(1-reject gs k z) ≤ (z-mu gs)*(z-mu gs) := by
    unfold reject threshold
    split
    · have := sq (z-mu gs); grind
    · have := Rat.mul_nonneg (show 0 ≤ mu gs-z-k*a/4 by grind)
        (show 0 ≤ mu gs-z+k*a/4 by grind)
      grind
  have t := tail gs _ _ e
  unfold rough at t
  have y : k*k*a*miss gs k ≤ 112 := by
    unfold miss
    apply Rat.le_of_mul_le_mul_left _ pa
    grind
  by_cases s : 0 ≤ miss gs k
  · have := Rat.mul_le_mul_of_nonneg_right i (Rat.mul_nonneg (sq k) s)
    grind
  · have := Rat.mul_nonneg (Rat.mul_nonneg (sq k) (show 0 ≤ H gs by grind))
       (show 0 ≤ -miss gs k by grind)
    grind

-- The two laws use identical ordered design parameters, but their
-- label probabilities can differ throughout.
def design (gs : Panel) := gs.map (fun g => (g.ps.length,g.x))

theorem sameInfo {gs ts : Panel} (same : design gs = design ts) : H gs = H ts := by
  induction gs generalizing ts with
  | nil => cases ts <;> simp_all [design,H,total]
  | cons g gs ih =>
    cases ts with
    | nil => simp [design] at same
    | cons t ts =>
      simp only [design,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
      have z := ih (ts := ts) same.2
      change target g + H gs = target t + H ts
      simp only [target,w,same.1.2,z]

theorem risk (gs ts : Panel) (same : design gs = design ts)
    (k : Rat) (hk : 0 < k) (u : k ≤ 1/2) (big : 0 < H gs)
    (h0 : M gs ≤ k*H gs/2) (h1 : k*H ts ≤ mu ts) (h2 : k*M ts ≤ mu ts) :
    k*k*H gs*(falseAlarm gs k + miss ts k) ≤ 176 := by
  have a := nullError gs k hk u big h0
  have e := sameInfo same
  have b := altError ts k hk (by rw [← e]; exact big) h1 h2
  rw [← e] at b
  grind

-- A vector of individual tolerances majorizes the absolute total.
def fits : List Pair → List Rat → Prop
  | [], [] => True
  | p::ps, a::as' => -a ≤ theta p ∧ theta p ≤ a ∧ fits ps as'
  | _, _ => False

theorem cap (ps : List Pair) (es : List Rat) (h : fits ps es) :
    -es.sum ≤ drift ps ∧ drift ps ≤ es.sum := by
  induction ps generalizing es with
  | nil => cases es <;> simp_all [fits,drift,total]
  | cons p ps ih =>
    cases es with
    | nil => simp [fits] at h
    | cons a es =>
      rw [fits] at h
      have := ih es h.2.2
      change -(a::es).sum ≤ theta p+drift ps ∧ theta p+drift ps ≤ (a::es).sum
      rw [List.sum_cons]
      grind

inductive covered : Panel → List (List Rat) → Prop where
  | nil : covered [] []
  | cons {g gs es ess} : fits g.ps es → covered gs ess → covered (g::gs) (es::ess)

def budget : Panel → List (List Rat) → Rat
  | g::gs, es::ess => c g*(es.sum*es.sum) + budget gs ess
  | _,_ => 0

theorem nullCaps {gs : Panel} {ess : List (List Rat)} (h : covered gs ess) :
    M gs ≤ budget gs ess := by
  induction h with
  | nil => simp [M,total,budget]
  | @cons g gs es ess hg _ ih =>
    have a := cap _ _ hg
    have b := Rat.mul_nonneg (show 0 ≤ es.sum-drift g.ps by grind)
      (show 0 ≤ es.sum+drift g.ps by grind)
    have e := Rat.mul_nonneg (wFacts g).2.2.2.2
      (show 0 ≤ es.sum*es.sum-drift g.ps*drift g.ps by grind)
    change c g*(drift g.ps*drift g.ps) + M gs ≤ _
    rw [budget]
    grind

def statistic : Panel → List Rat → Rat
  | g::gs,s::ss => score g s + statistic gs ss
  | _, _ => 0

theorem sameRule {gs ts : Panel} (same : design gs = design ts)
    (ss : List Rat) (k : Rat) :
    reject gs k (statistic gs ss) = reject ts k (statistic ts ss) := by
  have eq : statistic gs ss = statistic ts ss := by
    induction gs generalizing ts ss with
    | nil => cases ts <;> simp_all [design,statistic]
    | cons g gs ih =>
      cases ts with
      | nil => simp [design] at same
      | cons t ts =>
        simp only [design,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
        cases ss with
        | nil => rfl
        | cons z zs =>
          have h := ih (ts := ts) same.2 zs
          simp only [statistic,score,c,w,count,same.1.1,same.1.2,h]
  unfold reject threshold
  rw [sameInfo same,eq]

theorem certified {gs ts : Panel} {ess : List (List Rat)} (cov : covered gs ess)
    (same : design gs = design ts) (k : Rat) (hk : 0 < k) (u : k ≤ 1/2)
    (big : 0 < H gs) (bound : budget gs ess ≤ k*H gs/2)
    (alt : k*H ts ≤ M ts-V ts) (margin : k*M ts ≤ M ts-V ts) :
    k*k*H gs*(falseAlarm gs k + miss ts k) ≤ 176 :=
  risk gs ts same k hk u big (Rat.le_trans (nullCaps cov) bound) alt margin

#print axioms sameRule
#print axioms certified
#print axioms meanPanel
#print axioms momentPanel
#print axioms nullCaps
#print axioms nullError
#print axioms altError
#print axioms risk
end Mixed
