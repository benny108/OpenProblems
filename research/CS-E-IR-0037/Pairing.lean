-- Bin Huang (@benny108) with OpenAI Codex. CS-E-IR-0037, k = 2.
namespace Pairing
inductive Tree where
  | leaf
  | link (winner loser : Tree)
open Tree
def size : Tree → Nat
  | leaf => 1
  | link a b => size a + size b
def children : Tree → List Tree
  | leaf => []
  | link a b => b :: children a
def fast : Tree → Nat
  | leaf => 0
  | link a b => fast a + if size a ≤ 2*size b then 1 else 0
def debt : Tree → Nat
  | leaf => 0
  | link a b => debt a + debt b + if size a ≤ 2*size b then 0 else 1

theorem positive (a : Tree) : 0<size a := by
  induction a <;> simp [size] <;> omega

theorem growth (a : Tree) : 2^fast a ≤ size a * size a := by
  induction a with
  | leaf => simp [size,fast]
  | link a b ih _ =>
    simp only [size,fast]
    split
    · rw [Nat.pow_succ]
      have u := Nat.mul_le_mul_left (size a) (show size a ≤ 2*size b by assumption)
      have v := Nat.zero_le (size b*size b)
      grind
    · exact Nat.le_trans ih (Nat.mul_le_mul (by omega) (by omega))

theorem release (a : Tree) :
    (children a).length + ((children a).map debt).sum = fast a + debt a := by
  induction a with
  | leaf => simp [children,fast,debt]
  | link a b ih _ =>
    simp only [children, List.length_cons,List.map_cons,List.sum_cons,fast,debt]
    split <;> omega

def pot (l : List Tree) := l.length + (l.map debt).sum
def mass (l : List Tree) := (l.map size).sum
theorem conserve (a : Tree) : mass (children a)+1=size a := by
  induction a with
  | leaf => simp [mass,children,size]
  | link a b ih _ =>
    simp [mass,children,size] at *
    omega

-- q queries and d removals of a unique root.
inductive Run (n : Nat) : List Tree → Nat → Nat → Prop where
  | start : Run n (List.replicate n leaf) 0 0
  | reorder {xs ys q d} : Run n xs q d → xs.Perm ys → Run n ys q d
  | merge {a b xs q d} : Run n (a::b::xs) q d →
      (∀ t ∈ xs, size a ≤ size t ∧ size b ≤ size t) →
      Run n (link a b :: xs) (q+1) d
  | pop {a q d} : Run n [a] q d → Run n (children a) q (d+1)

theorem perm {l r : List Nat} (e : l.Perm r) : l.sum=r.sum := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => omega

theorem invariant {n xs q d} (run : Run n xs q d) :
    mass xs+d=n ∧ ∃ b : Nat, (∀ t ∈ xs, 2^b ≤ size t) ∧
      q+pot xs ≤ n+d*(3*n.log2+1)+b := by
  induction run with
  | start =>
    refine ⟨?_,0,fun t _ => by rw [Nat.pow_zero]; have := positive t; omega,?_⟩
    · simp only [Nat.add_zero]
      induction n with
      | zero => rfl
      | succ n ih =>
        simp [List.replicate_succ,mass,size] at *
        omega
    · simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add]
      induction n with
      | zero => decide
      | succ n ih =>
        simp [List.replicate_succ,pot,debt] at *
  | reorder _ p ih =>
    obtain ⟨m,b,s,u⟩ := ih
    have e := perm (p.map size)
    have f := perm (p.map debt)
    have l := p.length_eq
    unfold pot at *
    unfold mass at *
    exact ⟨by omega,b,fun t ht => s t (p.mem_iff.mpr ht),by omega⟩
  | @merge a b xs q d _ small ih =>
    obtain ⟨m,k,s,u⟩ := ih
    have ha := s a (by simp)
    have hb := s b (by simp)
    simp only [mass,pot,List.length_cons,List.map_cons,List.sum_cons,size,debt] at m u ⊢
    refine ⟨by omega,?_⟩
    by_cases e : size a ≤ 2*size b
    · refine ⟨k,?_,by rw [ite_eq_left e]; omega⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · simp only [size]; omega
      · exact s t (by simp [h])
    · refine ⟨k+1,?_,by rw [ite_eq_right e]; omega⟩
      intro t ht
      rw [Nat.pow_succ]
      rcases List.mem_cons.mp ht with rfl|h
      · simp only [size]; omega
      · have := small t h
        omega
  | @pop a q d _ ih =>
    obtain ⟨m,k,s,u⟩ := ih
    have ak := s a (by simp)
    simp [mass,pot] at m u
    have p := positive a
    have kl := (Nat.le_log2 (show n≠0 by omega)).mpr (show 2^k ≤ n by omega)
    have f : fast a < n.log2+1+(n.log2+1) := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      rw [Nat.pow_add]
      have lt : size a < 2^(n.log2+1) := Nat.lt_of_le_of_lt (by omega) Nat.lt_log2_self
      exact Nat.lt_of_le_of_lt (growth a) (Nat.mul_lt_mul_of_lt_of_lt lt lt)
    have c := conserve a
    have r := release a
    refine ⟨by omega,0,fun t _ => by rw [Nat.pow_zero]; have := positive t; omega,?_⟩
    rw [Nat.succ_mul]
    unfold pot
    omega

theorem queries {n q d m : Nat} {xs : List Tree} (run : Run n xs q d)
    (live : xs ≠ []) (before : d<m) :
    q ≤ n+(m-1)*(3*n.log2+1)+n.log2 := by
  obtain ⟨e,k,h,u⟩ := invariant run
  cases xs with
  | nil => contradiction
  | cons t ts =>
    have z := h t (by simp)
    have p := positive t
    simp only [mass,List.map_cons,List.sum_cons] at e
    have l := (Nat.le_log2 (show n≠0 by omega)).mpr (show 2^k ≤ n by omega)
    have := Nat.mul_le_mul_right (3*n.log2+1) (show d≤m-1 by omega)
    omega
end Pairing
#print axioms Pairing.queries
