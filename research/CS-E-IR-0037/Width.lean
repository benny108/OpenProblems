-- Bin Huang (@benny108) with OpenAI Codex. CS-E-IR-0037.
namespace Width
-- One list of selected depths per original chain.
theorem capacity (l : List Nat) (lo hi : Nat) (s : l.Pairwise (· < ·))
    (z : ∀ x ∈ l, lo ≤ x ∧ x ≤ hi) : l.length + lo ≤ hi+1 ∨ l=[] := by
  induction l generalizing lo with
  | nil => exact Or.inr rfl
  | cons a t ih =>
    have ha := z a (by simp)
    rw [List.pairwise_cons] at s
    have b := ih (a+1) s.2 (fun x hx => ⟨s.1 x hx,(z x (by simp [hx])).2⟩)
    left
    rw [List.length_cons]
    rcases b with h|rfl <;> simp_all <;> omega

theorem pack (ls : List (List Nat)) (p : Nat)
    (cond : ∀ l ∈ ls, l.Pairwise (· < ·) ∧ ∀ x ∈ l, x ≤ p) :
    ls.flatten.length ≤ ls.length*(p+1) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have a := cond l (by simp)
    have b := capacity l 0 p a.1 (fun x hx => ⟨Nat.zero_le _,a.2 x hx⟩)
    have c := ih (fun t ht => cond t (by simp [ht]))
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rcases b with h|rfl <;> simp_all <;> omega

-- Only nonterminal queries are charged. p is the minimum old depth outside
-- the query. At least p items become resolved before the next query.
inductive Trace (k w : Nat) : Nat → Nat → Prop where
  | start : Trace k w 0 0
  | next {q d p r : Nat} {ls : List (List Nat)} :
      Trace k w q d → ls.length ≤ w → ls.flatten.length=k →
      (∀ l ∈ ls, l.Pairwise (· < ·) ∧ ∀ x ∈ l, x ≤ p) →
      p ≤ r → Trace k w (q+1) (d+r)

theorem charge {k w q d : Nat} (t : Trace k w q d) :
    q*k ≤ w*(d+q) := by
  induction t with
  | start => simp
  | @next q d p r ls _ hw hk cond hr ih =>
    have e := Nat.le_trans (pack ls p cond) (Nat.mul_le_mul hw (Nat.succ_le_succ hr))
    rw [hk] at e
    rw [Nat.succ_mul,show d+r+(q+1)=d+q+(r+1) by omega,Nat.mul_add w (d+q)]
    exact Nat.add_le_add ih e
theorem sparse {k w q d : Nat} (t : Trace k w q d) (small : 2*w ≤ k) (top : d ≤ k)
    (pos : 0<k) : q ≤ 2*w := by
  have a := charge t
  have b := Nat.mul_le_mul_left w top
  have c := Nat.mul_le_mul_left q small
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_add] at a
  rw [Nat.mul_left_comm,Nat.mul_comm q w] at c
  rw [Nat.mul_assoc]
  omega

theorem sq (l : Nat) : l*l ≤ 4*2^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    rw [Nat.pow_succ]
    by_cases lo : l < 3
    · have : l=0 ∨ l=1 ∨ l=2 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    have t := Nat.mul_le_mul_left l (show 3 ≤ l by omega)
    grind

theorem dense {k n m q : Nat} (pos : 0<n) (hk : k≤n) (top : m≤k)
    (regime : k*k≤4*n)
    (bound : q*(k-1)≤n+m*(2*(k-1)+3*n.log2+1)) :
    q*(k-1)≤22*n := by
  have l := Nat.le_trans (sq n.log2) (Nat.mul_le_mul_left 4 (Nat.log2_self_le (by omega : n≠0)))
  have cross : k*n.log2 ≤ 4*n := by
    rcases Nat.le_total k n.log2 with e|e
    · exact Nat.le_trans (Nat.mul_le_mul_right _ e) l
    · exact Nat.le_trans (Nat.mul_le_mul_left _ e) regime
  have e := Nat.mul_le_mul top (show 2*(k-1)+3*n.log2+1 ≤ 2*k+3*n.log2+1 by omega)
  grind
end Width
#print axioms Width.sparse
#print axioms Width.dense
