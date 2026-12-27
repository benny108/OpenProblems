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


def weight (ts : List Subtree) := (ts.flatMap Subtree.prior).length
def slow (a : Nat) (ts : List Subtree) := S a (ts.map visit)

theorem line (a t : Nat) (ts : List Subtree)
    (nd : (ts.flatMap Subtree.prior).Nodup) (cov : covers ts) :
    2^t * slow a ts ≤ a * weight ts + 2^t * (a*t) := by
  induction t generalizing ts with
  | zero =>
    induction ts with
    | nil => simp [slow,S]
    | cons x xs ih =>
      rw [covers] at cov
      have le := inclusion _ _ nd cov.1
      rw [List.flatMap_cons,List.nodup_append] at nd
      specialize ih nd.2.1 cov.2
      simp only [slow,S,List.map_cons,List.filter_cons,weight,List.flatMap_cons,
        List.length_append,Nat.mul_add] at ih ⊢
      split
      · rename_i bad
        simp [fast,visit] at bad
        simp only [List.flatMap_cons,List.length_append] at le
        rw [List.length_cons]
        grind
      · omega
  | succ t prev =>
    induction ts with
    | nil => simp [slow,S]
    | cons x xs ih =>
      have old := prev _ nd cov
      rw [covers] at cov
      have le := inclusion _ _ nd cov.1
      rw [List.flatMap_cons,List.nodup_append] at nd
      specialize ih nd.2.1 cov.2
      by_cases low : weight (x::xs) ≤ 2^(t+1)
      · have z := Nat.mul_le_mul_left a low
        rw [Nat.pow_succ] at z ⊢
        grind
      · simp only [slow,S,List.map_cons,List.filter_cons,weight,List.flatMap_cons,
          List.length_append,Nat.mul_add] at ih ⊢
        split
        · rename_i bad
          simp [fast,visit] at bad
          change ¬ (weight (x::xs) ≤ _) at low
          change weight (x::xs) ≤ _ at le
          rw [List.length_cons,Nat.mul_succ,Nat.pow_succ]
          rw [Nat.pow_succ] at ih
          grind
        · omega

theorem depthBound (a t : Nat) (ts : List Subtree)
    (nd : (ts.flatMap Subtree.prior).Nodup) (cov : covers ts)
    (cap : weight ts ≤ 2^t) : slow a ts ≤ a*(t+1) := by
  have e := line a t ts nd cov
  have h := Nat.mul_le_mul_left a cap
  have p : 0 < 2^t := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_left _ p
  grind

theorem queryBound (a l n k m q t : Nat) (ha : 1 < a)
    (cap : n < a^l) (binary : n ≤ 2^t)
    (rows : List (List Visit)) (depths : List (List Subtree))
    (nr : rows.length = n) (ng : depths.length ≤ m+q)
    (len : rows.flatten.length = q*k)
    (same : rows.flatten.Perm ((depths.map (List.map visit)).flatten))
    (byItem : ∀ vs ∈ rows, chain n vs ∧ ∀ v ∈ vs, 0 < v.old)
    (byDepth : ∀ ts ∈ depths, (ts.flatMap Subtree.prior).Nodup ∧ covers ts ∧ weight ts ≤ n) :
    q*k ≤ n*l + (m+q)*(a*(t+1)) := by
  have f : F a rows.flatten ≤ rows.length*l := by
    apply aggregate
    intro vs hv
    exact lifetime a n l ha cap vs (byItem vs hv).1 (byItem vs hv).2
  have s : S a (depths.map (List.map visit)).flatten ≤
      (depths.map (List.map visit)).length*(a*(t+1)) := by
    apply aggregate
    intro vs hv
    obtain ⟨ts,h,rfl⟩ := List.mem_map.mp hv
    obtain ⟨nd,c,u⟩ := byDepth ts h
    exact depthBound a t ts nd c (Nat.le_trans u binary)
  rw [List.length_map] at s
  have e : S a rows.flatten = S a (depths.map (List.map visit)).flatten :=
    (same.filter _).length_eq
  have := splitCount a rows.flatten
  have := Nat.mul_le_mul_right (a*(t+1)) ng
  rw [nr] at f
  omega

theorem absorb (a l n k m q t : Nat)
    (b : q*k ≤ n*l + (m+q)*(a*(t+1)))
    (room : 2*(a*(t+1)) ≤ k) (top : m*(a*(t+1)) ≤ n*l) (kn : k ≤ n) :
    (q+1)*k ≤ n*(4*l+1) := by
  have x := Nat.mul_le_mul_left q room
  grind
#print axioms line
#print axioms depthBound
#print axioms queryBound
#print axioms absorb
end Growth
