-- Bin Huang (@benny108), with OpenAI Codex. CS-H-CI-0089, balanced binary submodel.
namespace Joint
abbrev Pair := Bool × Bool
abbrev Row := Pair × Pair
def score (x : Pair) : Int := if x.1 = x.2 then 1 else -1
def total (xs : List Pair) := (xs.map score).sum
def obs (xs : List Row) := xs.map Prod.fst
def gold (xs : List Row) := xs.map Prod.snd
def cost (f : Pair → Bool) (xs : List Row) : Nat :=
  (xs.map fun r => if f r.1 = f r.2 then 0 else 1).sum
def allowed (n g a : Nat) (xs : List Row) :=
  xs.length = 2*n ∧ cost Prod.fst xs ≤ g ∧ cost Prod.snd xs ≤ a
def valid (n g a : Nat) (est : List Pair → Int) (radius : Nat) :=
  ∀ xs, allowed n g a xs →
    - (radius:Int) ≤ total (gold xs) - est (obs xs) ∧
    total (gold xs) - est (obs xs) ≤ radius

theorem bound (xs : List Row) :
    let b : Int := 2*((cost Prod.fst xs:Int)+cost Prod.snd xs);
    -b ≤ total (gold xs)-total (obs xs) ∧ total (gold xs)-total (obs xs) ≤ b := by
  induction xs with
  | nil => simp [total,gold,obs,cost]
  | cons r xs ih =>
    obtain ⟨⟨t,y⟩,u,v⟩ := r
    cases t <;> cases y <;> cases u <;> cases v <;>
      simp [cost,total,gold,obs,score] at * <;> omega

def block (up treatment : Bool) : List Row :=
  let x : Pair := (false,true)
  let y : Pair := (false,false)
  let flip (p : Pair) : Pair := if treatment then (!p.1,p.2) else (p.1,!p.2)
  [(x,if up then flip x else x),(y,if up then y else flip y)]

def world (up : Bool) (g a r : Nat) :=
  (List.replicate g (block up true)).flatten ++
  (List.replicate a (block up false)).flatten ++
  (List.replicate r [( (false,true),(false,true)),((false,false),(false,false))] : List (List Row)).flatten

theorem repN (n : Nat) (l : List Nat) :
    (List.replicate n l).flatten.sum = n*l.sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

theorem repI (n : Nat) (l : List Int) :
    (List.replicate n l).flatten.sum = (n:Int)*l.sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Int.add_mul,Int.add_comm]

theorem facts (up : Bool) (g a r : Nat) :
    allowed (g+a+r) g a (world up g a r) ∧
    obs (world up g a r) = obs (world true g a r) ∧
    total (gold (world up g a r)) = (if up then 2 else -2)*((g:Int)+a) := by
  cases up <;> simp [world,block,allowed,obs,total,gold,cost,score,List.map_flatten,
    repN,repI,List.length_flatten] <;> omega

theorem minimax (n g a : Nat) (h : g+a ≤ n) :
    valid n g a total (2*(g+a)) ∧
    ∀ est radius, valid n g a est radius → 2*(g+a) ≤ radius := by
  constructor
  · intro xs hx
    have b := bound xs
    unfold allowed at hx
    omega
  · intro est radius ok
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
    subst n
    obtain ⟨p,_,v⟩ := facts true g a r
    obtain ⟨q,e,w⟩ := facts false g a r
    have l := (ok _ p).2
    have u := (ok _ q).1
    rw [v] at l
    rw [e,w] at u
    simp at l u
    omega
end Joint
#print axioms Joint.minimax
