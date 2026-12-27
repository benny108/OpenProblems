import Init
-- Bin Huang (@benny108), with OpenAI Codex. CS-E-IR-0037.
namespace BlitzLedger
structure Visit where
  before : Nat
  after : Nat
  rank : Nat

-- The previous query gives a persistent prefix of known predecessors.
def valid (k m : Nat) : List Visit → Prop
  | [] => True
  | [x] => x.rank < k ∧ x.before ≤ x.after ∧ x.after < m
  | x::y::l => x.rank < k ∧ x.before ≤ x.after ∧ x.after < m ∧
      x.before + x.rank ≤ y.after ∧ valid k m (y::l)

def advance (x : Visit) := x.after - x.before

theorem telescope (k m : Nat) (x : Visit) (xs : List Visit)
    (h : valid k m (x::xs)) :
    x.before + ((x::xs).map Visit.rank).sum ≤
      (m-1) + (k-1) + (xs.map advance).sum := by
  induction xs generalizing x with
  | nil =>
    simp [valid] at h
    simp
    omega
  | cons y l ih =>
    rw [valid] at h
    specialize ih y h.2.2.2.2
    simp only [List.map_cons,List.sum_cons,advance] at ih ⊢
    omega

theorem account (k m : Nat) (ls : List (List Visit))
    (h : ∀ l ∈ ls, valid k m l) :
    (ls.flatten.map Visit.rank).sum ≤
      ls.length * ((m-1)+(k-1)) + (ls.flatten.map advance).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    specialize ih (fun a ha => h a (by simp [ha]))
    have step : (l.map Visit.rank).sum ≤ (m-1)+(k-1)+(l.map advance).sum := by
      cases l with
      | nil => simp
      | cons x xs =>
        have z := telescope k m x xs (h _ (by simp))
        simp only [List.map_cons,List.sum_cons] at z ⊢
        omega
    simp only [List.flatten_cons,List.map_append,List.sum_append,List.length_cons,Nat.succ_mul]
    omega

theorem triangle (k : Nat) : 2*(List.range k).sum = k*(k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.sum_append]
    cases k <;> simp [Nat.succ_mul,Nat.mul_succ] at ih ⊢ <;> omega

theorem ps {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p <;> simp_all <;> omega

theorem cs (l : List Visit) (n : Nat) : (l.map (fun _ => n)).sum = l.length*n := by
  induction l <;> simp_all [Nat.succ_mul] <;> omega

def batch (k : Nat) (p : Nat) (l : List Visit) :=
  (l.map Visit.rank).Perm (List.range k) ∧ ∀ x ∈ l, advance x = p

theorem batches (k : Nat) (qs : List (Nat × List Visit))
    (h : ∀ q ∈ qs, batch k q.1 q.2) :
    2*((qs.flatMap Prod.snd).map Visit.rank).sum = qs.length*(k*(k-1)) ∧
    ((qs.flatMap Prod.snd).map advance).sum = k*(qs.map Prod.fst).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    specialize ih (fun a ha => h a (by simp [ha]))
    obtain ⟨perm,hp⟩ := h q (by simp)
    have len := perm.length_eq
    simp at len
    have e : (q.2.map advance).sum = k*q.1 := by
      have a : q.2.map advance = q.2.map (fun _ => q.1) :=
        List.map_congr_left hp
      rw [a]
      rw [cs,len]
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,
      List.map_cons,List.sum_cons,ps perm,e,Nat.succ_mul,Nat.mul_add]
    have tr := triangle k
    omega

theorem budget (k m n : Nat) (ls : List (List Visit)) (qs : List (Nat × List Visit))
    (len : ls.length = n) (h : ∀ l ∈ ls, valid k m l)
    (b : ∀ q ∈ qs, batch k q.1 q.2)
    (same : ls.flatten.Perm (qs.flatMap Prod.snd))
    (stop : (qs.map Prod.fst).sum ≤ m-1) :
    qs.length*(k*(k-1)) ≤ 2*(n*((m-1)+(k-1)) + k*(m-1)) := by
  have a := account k m ls h
  obtain ⟨x,y⟩ := batches k qs b
  rw [len,ps (same.map Visit.rank),ps (same.map advance),y] at a
  have := Nat.mul_le_mul_left k stop
  omega

theorem small (k m n q : Nat) (hk : 2 ≤ k) (hm : m ≤ k) (hn : k ≤ n)
    (b : q*(k*(k-1)) ≤ 2*(n*((m-1)+(k-1)) + k*(m-1))) :
    (q+1)*k ≤ 7*n := by
  have a := Nat.mul_le_mul_left n (show m-1 ≤ k-1 by omega)
  have c := Nat.mul_le_mul hn (show m-1 ≤ k-1 by omega)
  rw [Nat.mul_add n,← Nat.mul_assoc q] at b
  have e : q*k ≤ 6*n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k-1 by omega)
    rw [Nat.mul_assoc 6]
    omega
  rw [Nat.succ_mul]
  omega
#print axioms budget
#print axioms small
end BlitzLedger

namespace BlitzLedger
-- Number selected vertices in query outcome order, starting at zero.
-- Outside vertices have separate indices, also starting at zero.
def hits (k : Nat) (pred : Nat → Bool) :=
  ((List.range k).filter pred).length

theorem rankWitness (k i : Nat) (pred : Nat → Bool)
    (many : i < hits k pred) : ∃ j, i ≤ j ∧ j < k ∧ pred j = true := by
  induction k with
  | zero => simp [hits] at many
  | succ k ih =>
    by_cases early : i < hits k pred
    · obtain ⟨j,a,b,c⟩ := ih early
      exact ⟨j,a,by omega,c⟩
    have le : hits k pred ≤ k := by
      simpa [hits] using List.length_filter_le pred (List.range k)
    unfold hits at *
    cases e : pred k <;> simp [List.range_succ,List.filter_append,e] at many
    · omega
    · exact ⟨k,by omega,by omega,e⟩

-- A selected vertex of old residual in-reach p forces at least p
-- resolved vertices after the query. No assumption on the tie-break.
theorem forcedPrefix (k r p : Nat) (depth : Nat → Nat)
    (inside : Nat → Nat → Bool) (outside : Nat → Nat → Bool)
    (after : Nat → Nat → Prop)
    (priority : ∀ y, y < r → p ≤ depth y)
    (counts : ∀ y, y < r → depth y = hits k (inside y) + hits r (outside y))
    (descent : ∀ y z, y < r → z < r → outside y z = true → depth z < depth y)
    (chain : ∀ i j y, i ≤ j → j < k → y < r → inside y j = true → after i y)
    (propagate : ∀ i z y, i < k → z < r → y < r →
       after i z → outside y z = true → after i y) :
    ∀ i, i < k → i < p → ∀ y, y < r → after i y := by
  intro i ik ip y hy
  suffices ∀ n z, z < r → depth z ≤ n → after i z from this (depth y) y hy (by omega)
  intro n
  induction n with
  | zero =>
    intro z hz h
    have := priority z hz
    omega
  | succ n ih =>
    intro z hz h
    by_cases more : 0 < hits r (outside z)
    · obtain ⟨u,_,ur,e⟩ := rankWitness r 0 _ more
      have := descent z u hz ur e
      exact propagate i u z ik ur hz (ih u ur (by omega)) e
    have := priority z hz
    have := counts z hz
    obtain ⟨j,a,b,c⟩ := rankWitness k i (inside z) (by omega)
    exact chain i j z a b hz c
#print axioms forcedPrefix
end BlitzLedger
