-- Bin Huang (@benny108) with OpenAI Codex. CS-E-IR-0037.
namespace Wide
-- Root tree sizes in decreasing hidden preference, excluding the final root.
-- z is the final root size. A slow head outweighs twice its entire suffix.
def slow (z : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => slow z xs + if 2*(xs.sum+z)<x then 1 else 0

theorem suffix (z : Nat) (xs : List Nat) :
    2^(slow z xs)*z ≤ xs.sum+z := by
  induction xs with
  | nil => simp [slow]
  | cons x xs ih =>
    simp only [slow,List.sum_cons]
    split
    · rw [Nat.pow_succ,Nat.mul_right_comm]
      omega
    · simpa using (show 2^(slow z xs)*z ≤ x + xs.sum + z by omega)

theorem jump (z hi : Nat) (xs : List Nat) (cap : ∀ x ∈ xs, x ≤ hi)
    (last : z ≤ hi) : 2^(slow z xs)*z ≤ hi := by
  induction xs with
  | nil => simpa [slow] using last
  | cons x xs ih =>
    have h := cap x (by simp)
    have t := ih (fun y hy => cap y (by simp [hy]))
    simp only [slow]
    split
    · have := suffix z xs
      rw [Nat.pow_succ,Nat.mul_right_comm]
      omega
    · simpa using t

-- Every full query increments the exponent of the current minimum by its slow count.
theorem advance (z hi b : Nat) (xs : List Nat) (cap : ∀ x ∈ xs, x ≤ hi)
    (last : z ≤ hi) (floor : 2^b ≤ z) :
    2^(b+slow z xs) ≤ hi := by
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ floor) (jump z hi xs cap last)

-- A vertex's reachable subtree never shrinks before removal.
-- Each fast link it creates multiplies size by at least 3/2.
inductive History : Nat → Nat → Prop where
  | start : History 1 0
  | grow {a b f} : History a f → a ≤ b → History b f
  | win {a b f} : History a f → 3*a ≤ 2*b → History b (f+1)

theorem lifetime {a f n : Nat} (h : History a f) (cap : a ≤ n) :
    f ≤ 2*n.log2+1 := by
  have bound : 2^f ≤ a*a := by
    clear cap
    induction h with
    | start => decide
    | grow _ e ih => exact Nat.le_trans ih (Nat.mul_le_mul e e)
    | @win a b f _ e ih =>
      have p := Nat.mul_le_mul e e
      rw [Nat.pow_succ]
      have := Nat.zero_le (a*a)
      grind
  have lt := Nat.lt_of_le_of_lt cap Nat.lt_log2_self
  have u := Nat.lt_of_le_of_lt bound (Nat.mul_lt_mul_of_lt_of_lt lt lt)
  rw [← Nat.pow_add] at u
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp u
  omega

-- h = k-1. State: queries, removals, live fast edges, current minimum exponent.
-- A mixed query and the resulting unique-root removal form a single step.
inductive Ledger (n h : Nat) : Nat → Nat → Nat → Nat → Prop where
  | start : Ledger n h 0 0 0 0
  | full {q d e b z hi : Nat} {xs : List Nat} :
      Ledger n h q d e b → xs.length=h → (∀ x ∈ xs, x ≤ hi) →
      z ≤ hi → hi ≤ n → 2^b ≤ z →
      Ledger n h (q+1) d (e+(h-slow z xs)) (b+slow z xs)
  | peel {q d e b a f r : Nat} :
      Ledger n h q d e b → History a f → a ≤ n → e ≤ r+f →
      Ledger n h q (d+1) r 0
  | mixed {q d e b a f r : Nat} :
      Ledger n h q d e b → History a f → a ≤ n → e ≤ r+f+h →
      Ledger n h (q+1) (d+1) r 0

theorem account {n h q d e b : Nat} (p : Ledger n h q d e b) :
    b ≤ n.log2 ∧ q*h ≤ e + d*(2*h+3*n.log2+1) + b := by
  induction p with
  | start => simp
  | @full q d e b z hi xs _ _ cap last hn lo ih =>
    have v := Nat.le_trans (advance z hi b xs cap last lo) hn
    have pos := Nat.two_pow_pos (b+slow z xs)
    rw [Nat.succ_mul]
    exact ⟨(Nat.le_log2 (by omega)).mpr v,by omega⟩
  | peel _ hist cap _ ih =>
    have := lifetime hist cap
    rw [Nat.succ_mul]
    omega
  | mixed _ hist cap _ ih =>
    have := lifetime hist cap
    rw [Nat.succ_mul,Nat.succ_mul]
    omega

theorem budget {n h q m e : Nat} (p : Ledger n h q m e 0) (cap : e ≤ n) :
    q*h ≤ n + m*(2*h+3*n.log2+1) := by
  have := account p
  omega
end Wide
#print axioms Wide.budget
