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

-- Group by old depth and old size bucket, in query outcome order.
def cell (a b : Nat) : List Visit → Prop
  | [] => True
  | v::vs => v.old < a*b ∧ (vs.length+1)*b ≤ v.new ∧ cell a b vs

theorem few (a b : Nat) (vs : List Visit) (g : cell a b vs) : S a vs ≤ a*a := by
  induction vs with
  | nil => simp [S]
  | cons v vs ih =>
    rw [cell] at g
    by_cases f : a*v.old ≤ v.new
    · simpa [S,fast,f] using ih g.2.2
    have e := Nat.mul_le_mul_left a (Nat.le_of_lt g.1)
    rw [← Nat.mul_assoc] at e
    have t : (vs.length+1)*b < a*a*b := by omega
    have := Nat.lt_of_mul_lt_mul_right t
    exact Nat.le_trans (List.length_filter_le _ _) (by simp; omega)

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

-- q omits the terminal query. Each depth has at most l size buckets.
theorem budget (a l n k m q : Nat) (ha : 1 < a) (cap : n < a^l)
    (rows groups : List (List Visit))
    (nr : rows.length = n) (ng : groups.length ≤ (m+q)*l)
    (len : rows.flatten.length = q*k) (same : rows.flatten.Perm groups.flatten)
    (byItem : ∀ vs ∈ rows, chain n vs ∧ ∀ v ∈ vs, 0 < v.old)
    (byCell : ∀ vs ∈ groups, ∃ b, cell a b vs) :
    q*k ≤ n*l + (m+q)*l*(a*a) := by
  have f : F a rows.flatten ≤ rows.length*l := by
    apply aggregate
    intro vs hv
    exact lifetime a n l ha cap vs (byItem vs hv).1 (byItem vs hv).2
  have s : S a groups.flatten ≤ groups.length*(a*a) := by
    apply aggregate
    intro vs hv
    obtain ⟨b,g⟩ := byCell vs hv
    exact few a b vs g
  have e : S a rows.flatten = S a groups.flatten :=
    (same.filter _).length_eq
  have := splitCount a rows.flatten
  have := Nat.mul_le_mul_right (a*a) ng
  rw [nr] at f
  omega

theorem uniform (a l n k m q : Nat)
    (b : q*k ≤ n*l + (m+q)*l*(a*a))
    (room : 2*(l*(a*a)) ≤ k) (top : m*(a*a) ≤ n) (kn : k ≤ n) :
    (q+1)*k ≤ n*(4*l+1) := by
  have x := Nat.mul_le_mul_left q room
  have y := Nat.mul_le_mul_left l top
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at b ⊢
  grind
#print axioms budget
#print axioms uniform
end Growth

namespace Growth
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

theorem fromSubtrees (a b : Nat) (ts : List Subtree)
    (size : ∀ x ∈ ts, b ≤ x.prior.length ∧ x.prior.length < a*b)
    (disjoint : (ts.flatMap Subtree.prior).Nodup) (nested : covers ts) :
    cell a b (ts.map visit) := by
  induction ts with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [covers] at nested
    have le := Nat.le_trans (mass b (x::xs) (fun y hy => (size y hy).1))
      (inclusion _ _ disjoint nested.1)
    rw [List.flatMap_cons,List.nodup_append] at disjoint
    rw [List.map_cons,cell,List.length_map]
    exact ⟨(size x (by simp)).2,le,ih (fun y hy => size y (by simp [hy])) disjoint.2.1 nested.2⟩
#print axioms fromSubtrees
end Growth
