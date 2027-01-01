import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
/- Bin Huang (@benny108), assisted by OpenAI Codex. OP-AR1717. -/
namespace SpillFree
open Finset
variable {S I : Type} 
variable (step : S → I → S) (start : S) (ok : S → Prop)

variable [Fintype I] [DecidableEq S] in
def ball : ℕ → Finset S
  | 0 => {start}
  | t+1 => ball t ∪ (ball t).biUnion fun s => univ.image (step s)

def lower (k : ℕ) := ∃ p : S → ℕ, p start = 0 ∧
  (∀ s i, p (step s i) ≤ p s + 1) ∧ ∀ s, ok s → k ≤ p s

def hit (k : ℕ) := ∃ code : List I, code.length = k ∧ ok (code.foldl step start)

theorem sound {k : ℕ} (h : lower step start ok k) {j : ℕ}
    (r : hit step start ok j) : k ≤ j := by
  obtain ⟨p,a,b,c⟩ := h
  obtain ⟨l,rfl,z⟩ := r
  have aux (v : List I) (s : S) : p (v.foldl step s) ≤ p s + v.length := by
    induction v generalizing s with
    | nil => simp
    | cons i v ih =>
      simp only [List.foldl_cons,List.length_cons]
      have := ih (step s i)
      have := b s i
      omega
  exact (c _ z).trans (by simpa [a] using aux l start)

variable [Fintype I] [DecidableEq S]
theorem grows (k : ℕ) : ball step start k ⊆ ball step start (k+1) := by
  rw [ball]
  exact subset_union_left

theorem extend {s : S} {k : ℕ} (h : s ∈ ball step start k) (i : I) :
    step s i ∈ ball step start (k+1) := by
  rw [ball]
  exact mem_union_right _ (mem_biUnion.mpr ⟨s,h,mem_image_of_mem _ (mem_univ i)⟩)

theorem extract {s : S} {k : ℕ} (h : s ∈ ball step start k) :
    ∃ l : List I, l.length ≤ k ∧ l.foldl step start = s := by
  induction k generalizing s with
  | zero =>
    simp only [ball,mem_singleton] at h
    exact ⟨[],le_rfl,h.symm⟩
  | succ k ih =>
    rw [ball] at h
    rcases mem_union.mp h with h|h
    · obtain ⟨v,e,z⟩ := ih h
      exact ⟨v,by omega,z⟩
    · obtain ⟨t,m,u⟩ := mem_biUnion.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp u
      obtain ⟨v,e,z⟩ := ih m
      exact ⟨v++[i],by simpa using e,by simp [List.foldl_append,z]⟩

theorem certify (k : ℕ) (h : ∀ j < k, ∀ s ∈ ball step start j, ¬ ok s) :
    lower step start ok k := by
  classical
  have e (s : S) : ∃ j, s ∈ ball step start j ∨ j = k := ⟨k,Or.inr rfl⟩
  let p := fun s => Nat.find (e s)
  have spec (s) : s ∈ ball step start (p s) ∨ p s = k := Nat.find_spec (e s)
  have cap (s) : p s ≤ k := Nat.find_min' (e s) (Or.inr rfl)
  refine ⟨p,Nat.eq_zero_of_le_zero (Nat.find_min' (e start) (Or.inl (by simp [ball]))),?_,?_⟩
  · intro s i
    rcases spec s with m|m
    · exact Nat.find_min' (e _) (Or.inl (extend step start m i))
    · rw [m]
      exact (cap _).trans (Nat.le_succ _)
  · intro s z
    by_contra! t
    exact h _ t s ((spec s).resolve_right t.ne) z

theorem tight [Fintype S] :
    (∃ k < Fintype.card S, hit step start ok k ∧ lower step start ok k) ∨
    (∃ U : Finset S, start ∈ U ∧ (∀ s ∈ U, ∀ i, step s i ∈ U) ∧
      ∀ s ∈ U, ¬ ok s) := by
  classical
  let N := Fintype.card S
  have stable : ∃ t < N, ball step start (t+1) ⊆ ball step start t := by
    by_contra! bad
    have big (j : ℕ) (a : j ≤ N) : j+1 ≤ (ball step start j).card := by
      induction j with
      | zero => simp [ball]
      | succ j ih =>
        have lt := card_lt_card (show ball step start j ⊂ ball step start (j+1) from
          ⟨grows step start j,bad j a⟩)
        have prev := ih (by omega)
        omega
    exact (Nat.not_succ_le_self N) ((big N le_rfl).trans (card_le_univ _))
  obtain ⟨t,lt,sub⟩ := stable
  by_cases found : ∃ k, k ≤ t ∧ hit step start ok k
  · left
    let k := Nat.find found
    obtain ⟨u,v⟩ := Nat.find_spec found
    refine ⟨k,lt_of_le_of_lt u lt,v,certify step start ok k ?_⟩
    intro j hj s hs z
    obtain ⟨l,le,e⟩ := extract step start hs
    have b : k ≤ l.length := Nat.find_min' found
      ⟨le.trans (hj.le.trans u),l,rfl,by rw [e];exact z⟩
    exact (not_le_of_gt hj) (b.trans le)
  · right
    have init (i : ℕ) : start ∈ ball step start i := by
      induction i with
      | zero => simp [ball]
      | succ i ih => exact grows step start i ih
    refine ⟨ball step start t,init t,fun s h i => sub (extend step start h i),?_⟩
    intro s h z
    obtain ⟨l,u,e⟩ := extract step start h
    exact found ⟨l.length,u,l,rfl,by rw [e];exact z⟩

end SpillFree

namespace Packed32
open SpillFree
abbrev Word := Fin 32 → Bool
abbrev Reg (r : ℕ) := Fin r → Word
abbrev Source (r : ℕ) := Fin r ⊕ Word
abbrev Op (r : ℕ) :=
  (Source r × Source r × Source r × (Bool → Bool → Bool → Bool)) ⊕
  (Fin r × Bool × Fin 32) ⊕ (Fin r × Fin r × (Fin 4 → Fin 8))
abbrev Cmd (r : ℕ) := Fin r × Op r
variable {r : ℕ} {X : Type}

def read (v : Reg r) : Source r → Word
  | .inl i => v i
  | .inr c => c

def eval (v : Reg r) : Op r → Word
  | .inl (a,b,c,f) => fun i => f (read v a i) (read v b i) (read v c i)
  | .inr (.inl (a,left,k)) => fun i =>
    if left then
      if k.val ≤ i.val then v a ⟨i.val-k.val,by omega⟩ else false
    else if h : i.val+k.val < 32 then v a ⟨i.val+k.val,h⟩ else false
  | .inr (.inr (a,b,sel)) => fun i =>
    let j := sel ⟨i.val/8,by omega⟩
    v (if j.val < 4 then a else b) ⟨8*(j.val%4)+i.val%8,by omega⟩

def run (v : X → Reg r) (c : Cmd r) : X → Reg r :=
  fun x i => if i = c.1 then eval (v x) c.2 else v x i

def goal (target : X → Word) (v : X → Reg r) := ∃ i, ∀ x, v x i = target x

theorem projected {Y : Type} (sample : Y → X) (v : X → Reg r) (target : X → Word)
    {k j : ℕ} (h : lower run (v ∘ sample) (goal (target ∘ sample)) k)
    (a : hit run v (goal target) j) : k ≤ j := by
  obtain ⟨l,rfl,i,u⟩ := a
  have eq (p : List (Cmd r)) (s : X → Reg r) :
      p.foldl run (s ∘ sample) = (p.foldl run s) ∘ sample := by
    induction p generalizing s with
    | nil => rfl
    | cons c p ih => exact ih (run s c)
  apply sound _ _ _ h
  refine ⟨l,rfl,i,?_⟩
  rw [eq]
  exact fun y => u (sample y)

theorem exactCount [Fintype X] [DecidableEq X] (v : X → Reg r) (target : X → Word) :
    (∃ k < Fintype.card (X → Reg r), hit run v (goal target) k ∧ lower run v (goal target) k) ∨
    (∃ U : Finset (X → Reg r), v ∈ U ∧ (∀ s ∈ U, ∀ i, run s i ∈ U) ∧
      ∀ s ∈ U, ¬ goal target s) := by
  classical
  exact tight run v (goal target)
end Packed32

namespace Packed32
open SpillFree
variable {r : ℕ}
def quiet (v : Bool → Reg r) := ∀ a i, i ≠ 0 → v false a i = v true a i

theorem noSingle (v : Bool → Reg r) (q : quiet v) (o : Op r) :
    eval (v false) o 0 = eval (v true) o 0 ∨
    eval (v false) o 2 = eval (v true) o 2 := by
  have read2 (a : Source r) : read (v false) a 2 = read (v true) a 2 := by
    cases a with
    | inl i => exact q i 2 (by decide)
    | inr => rfl
  rcases o with ⟨a,b,c,f⟩|⟨a,l,k⟩|⟨a,b,sel⟩
  · right
    simp only [eval,read2]
  · have same (i : Fin 32) (ne : k ≠ i) :
        eval (v false) (.inr (.inl (a,l,k))) i =
        eval (v true) (.inr (.inl (a,l,k))) i := by
      simp only [eval]
      split
      · split
        · apply q; intro eq; have z := congrArg Fin.val eq; simp only [Fin.val_zero] at z; omega
        · rfl
      · split
        · apply q; intro eq; have z := congrArg Fin.val eq; simp only [Fin.val_zero] at z; omega
        · rfl
    by_cases h : k = 0
    · exact Or.inr (same 2 (by rw [h]; decide))
    · exact Or.inl (same 0 h)
  · right
    simp only [eval]
    apply q
    simp

theorem twoNeeded (v : Bool → Reg r) (q : quiet v) (y : Bool → Word)
    (d : y false 0 ≠ y true 0) (e : y false 2 ≠ y true 2)
    {j : ℕ} (h : hit run v (goal y) j) : 2 ≤ j := by
  obtain ⟨l,rfl,i,t⟩ := h
  have ne (a : Fin 32) (u : y false a ≠ y true a) :
      l.foldl run v false i a ≠ l.foldl run v true i a := by rw [t,t];exact u
  have m := ne 0 d
  have n := ne 2 e
  rcases l with _|⟨c,_|⟨b,l⟩⟩
  · exact (n (q i 2 (by decide))).elim
  · by_cases h : i = c.1
    · simp only [List.foldl_cons,List.foldl_nil,run,h,ite_true] at m n
      exact ((noSingle v q c.2).elim m n).elim
    · simp only [List.foldl_cons,List.foldl_nil,run,h,ite_false] at n
      exact (n (q i 2 (by decide))).elim
  · simp
end Packed32

namespace Packed32
open SpillFree
def nativeTest (b : Bool) : Word := fun i =>
  (if b then (14 : ℕ) else 11).testBit i.val

theorem prefixWitness {r j : ℕ} (v : Bool → Reg r) (q : quiet v)
    (y : Bool → Word) (lo : ∀ b (i : Fin 32), i.val < 4 → y b i = nativeTest b i)
    (h : hit run v (goal y) j) : 2 ≤ j := by
  apply twoNeeded v q y _ _ h
  · rw [lo false 0 (by decide),lo true 0 (by decide)]
    decide
  · rw [lo false 2 (by decide),lo true 2 (by decide)]
    decide
end Packed32
