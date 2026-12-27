import Init
-- Bin Huang (@benny108) with OpenAI Codex. CS-E-IR-0037.
namespace Growth

-- Visits store sizes of inclusive descendant sets.
structure Visit where
  old : Nat
  new : Nat

def fast (a : Nat) (v : Visit) := decide (a*v.old ≤ v.new)
def F (a : Nat) (vs : List Visit) := (vs.filter (fast a)).length
def S (a : Nat) (vs : List Visit) := (vs.filter (fun v => !(fast a v))).length

def chain (n : Nat) : List Visit → Prop
  | [] => True
  | [v] => v.old ≤ v.new ∧ v.new ≤ n
  | v::w::vs => v.old ≤ v.new ∧ v.new ≤ w.old ∧ chain n (w::vs)

theorem gains (a n : Nat) (v : Visit) (vs : List Visit) (g : chain n (v::vs)) :
    a ^ F a (v::vs) * v.old ≤ n := by
  induction vs generalizing v with
  | nil =>
    simp only [chain] at g
    by_cases f : a*v.old ≤ v.new <;> simp [F,fast,f] <;> omega
  | cons w vs ih =>
    rw [chain] at g
    specialize ih w g.2.2
    have step := Nat.le_trans (Nat.mul_le_mul_left (a ^ F a (w::vs)) g.2.1) ih
    by_cases f : a*v.old ≤ v.new
    · have e : F a (v::w::vs) = F a (w::vs)+1 := by
        simp only [F,List.filter_cons,fast,decide_eq_true_eq,f,ite_true,List.length_cons]
      rw [e,Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ f) step
    · have e : F a (v::w::vs) = F a (w::vs) := by
        simp only [F,List.filter_cons,fast,decide_eq_true_eq,f,ite_false]
      rw [e]
      exact Nat.le_trans (Nat.mul_le_mul_left _ g.1) step

theorem lifetime (a n l : Nat) (ha : 1 < a) (cap : n < a^l)
    (vs : List Visit) (g : chain n vs) (pos : ∀ v ∈ vs, 0 < v.old) :
    F a vs ≤ l := by
  cases vs with
  | nil => simp [F]
  | cons v vs =>
    have h := gains a n v vs g
    have u := pos v (by simp)
    have e := Nat.mul_le_mul_left (a ^ F a (v::vs)) (show 1 ≤ v.old by omega)
    rw [Nat.mul_one] at e
    by_cases b : F a (v::vs) ≤ l
    · exact b
    have := Nat.pow_le_pow_right (show 0 < a by omega) (show l ≤ F a (v::vs) by omega)
    omega

theorem aggregate (p : Visit → Bool) (ls : List (List Visit)) (b : Nat)
    (ok : ∀ l ∈ ls, (l.filter p).length ≤ b) :
    (ls.flatten.filter p).length ≤ ls.length*b := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have z := ok l (by simp)
    specialize ih (fun t h => ok t (by simp [h]))
    simp only [List.flatten_cons,List.filter_append,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem splitCount (a : Nat) (vs : List Visit) : F a vs + S a vs = vs.length := by
  induction vs with
  | nil => simp [F,S]
  | cons v vs ih =>
    cases e : fast a v <;> simp [F,S,e] at ih ⊢ <;> omega

structure Subtree where
  prior : List Nat
  post : List Nat

def visit (t : Subtree) : Visit := ⟨t.prior.length,t.post.length⟩

theorem inclusion (xs ys : List Nat) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,h⟩ := List.nodup_cons.mp nd
    have mem := sub (show x ∈ x::xs by simp)
    have z : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    specialize ih _ h z
    rw [List.length_erase_of_mem mem] at ih
    have : 0 < ys.length := by cases ys <;> simp_all
    simp; omega

def covers : List Subtree → Prop
  | [] => True
  | x::xs => (x::xs).flatMap Subtree.prior ⊆ x.post ∧ covers xs


theorem mass (b : Nat) (ts : List Subtree)
    (lo : ∀ x ∈ ts, b ≤ x.prior.length) :
    ts.length*b ≤ (ts.flatMap Subtree.prior).length := by
  induction ts with
  | nil => simp
  | cons x xs ih =>
    specialize ih (fun y hy => lo y (by simp [hy]))
    have := lo x (by simp)
    rw [List.length_cons,Nat.succ_mul,List.flatMap_cons,List.length_append]
    omega


-- A fixed old depth and one dyadic interval [b,2b).
theorem bucket (a b : Nat) (ts : List Subtree)
    (size : ∀ x ∈ ts, b ≤ x.prior.length ∧ x.prior.length < 2*b)
    (nd : (ts.flatMap Subtree.prior).Nodup) (cov : covers ts) :
    S a (ts.map visit) ≤ 2*a := by
  induction ts with
  | nil => simp [S]
  | cons x xs ih =>
    rw [covers] at cov
    have le := Nat.le_trans (mass b (x::xs) (fun y hy => (size y hy).1))
      (inclusion _ _ nd cov.1)
    rw [List.flatMap_cons,List.nodup_append] at nd
    by_cases f : a*x.prior.length ≤ x.post.length
    · specialize ih (fun y hy => size y (by simp [hy])) nd.2.1 cov.2
      simpa [S,fast,visit,f] using ih
    have z := Nat.mul_le_mul_left a (Nat.le_of_lt (size x (by simp)).2)
    have lt : (x::xs).length*b < (2*a)*b := by
      rw [Nat.mul_comm 2 a,Nat.mul_assoc]; omega
    have small := Nat.lt_of_mul_lt_mul_right lt
    unfold S
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_map]; omega)

structure Round where
  lo : Nat
  hi : Nat
  peeled : Nat
  cells : Nat

-- The floor resets only if a position was resolved.
def phase (t floor : Nat) : List Round → Prop
  | [] => True
  | r::rs => floor ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ t ∧
    r.cells ≤ r.hi-r.lo+1+r.peeled*(t+1) ∧
    phase t (if r.peeled = 0 then r.hi else 0) rs

theorem intervals (t floor : Nat) (rs : List Round)
    (cap : floor ≤ t) (ok : phase t floor rs) :
    (rs.map Round.cells).sum + floor ≤
      rs.length + t + (rs.map Round.peeled).sum*(2*t+1) := by
  induction rs generalizing floor with
  | nil => simpa using cap
  | cons r rs ih =>
    rw [phase] at ok
    obtain ⟨l,h,u,c,z⟩ := ok
    specialize ih _ (by split <;> omega) z
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one]
    by_cases p : r.peeled = 0
    · simp [p] at c ih ⊢
      grind
    · have := Nat.mul_le_mul_right t (show 1 ≤ r.peeled by omega)
      simp [p] at ih
      grind

-- Untouched roots and the newly joined tree all dominate the old maximum.
theorem nextFloor (oldMax joined : Nat) (untouched selected : List Nat)
    (pos : 0 < oldMax) (join : oldMax ≤ joined) (sorted : ∀ u ∈ untouched, oldMax ≤ u)
    (next : ∀ v ∈ selected, v ∈ joined::untouched) :
    ∀ v ∈ selected, oldMax.log2 ≤ v.log2 := by
  intro v hv
  have le : oldMax ≤ v := by
    rcases List.mem_cons.mp (next v hv) with e|e
    · exact e ▸ join
    · exact sorted v e
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans ((Nat.le_log2 (by omega)).mp (Nat.le_refl oldMax.log2)) le)

theorem phaseBudget (a l n k m t : Nat) (ha : 1 < a) (cap : n < a^l)
    (rows : List (List Visit)) (groups : List (List Subtree)) (rs : List Round)
    (nr : rows.length = n) (ng : groups.length = (rs.map Round.cells).sum)
    (order : phase t 0 rs) (stop : (rs.map Round.peeled).sum < m)
    (len : rows.flatten.length = rs.length*k)
    (same : rows.flatten.Perm ((groups.map (List.map visit)).flatten))
    (byItem : ∀ vs ∈ rows, chain n vs ∧ ∀ v ∈ vs, 0 < v.old)
    (byGroup : ∀ ts ∈ groups, (ts.flatMap Subtree.prior).Nodup ∧ covers ts ∧
      ∃ b, ∀ x ∈ ts, b ≤ x.prior.length ∧ x.prior.length < 2*b) :
    rs.length*k ≤ n*l + (rs.length + m*(2*t+1))*(2*a) := by
  have f : F a rows.flatten ≤ rows.length*l := by
    apply aggregate
    intro vs hv
    exact lifetime a n l ha cap vs (byItem vs hv).1 (byItem vs hv).2
  have s : S a (groups.map (List.map visit)).flatten ≤
      (groups.map (List.map visit)).length*(2*a) := by
    apply aggregate
    intro vs hv
    obtain ⟨ts,h,rfl⟩ := List.mem_map.mp hv
    obtain ⟨nd,c,b,u⟩ := byGroup ts h
    exact bucket a b ts u nd c
  rw [List.length_map] at s
  have e : S a rows.flatten = S a (groups.map (List.map visit)).flatten :=
    (same.filter _).length_eq
  have := splitCount a rows.flatten
  have r := intervals t 0 rs (by omega) order
  have z := Nat.mul_le_mul_right (2*t+1) stop
  rw [Nat.succ_mul] at z
  have := Nat.mul_le_mul_right (2*a) (show groups.length ≤ rs.length + m*(2*t+1) by omega)
  rw [nr] at f
  omega

theorem absorb (a l n k m q t : Nat)
    (b : q*k ≤ n*l + (q + m*(2*t+1))*(2*a))
    (room : 4*a ≤ k) (kn : k ≤ n) :
    (q+1)*k ≤ n*(2*l+1) + 4*a*m*(2*t+1) := by
  have := Nat.mul_le_mul_left q room
  grind
#print axioms nextFloor
#print axioms phaseBudget
#print axioms absorb
end Growth
