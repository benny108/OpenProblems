import Init
namespace SharedAudit
abbrev V := Nat → Int
def zero : V := fun _ => 0
def add (x y : V) : V := fun i => x i + y i

-- Scores shifted by the items whose proxy labels are wrong.
inductive Feasible : List V → Nat → V → Prop
| nil : Feasible [] 0 zero
| skip {xs k s} (x) : Feasible xs k s → Feasible (x::xs) k s
| take {xs k s} (x) : Feasible xs k s → Feasible (x::xs) (k+1) (add x s)

def fixed (xs : List V) (k : Nat) :=
  ∀ s t, Feasible xs k s → Feasible xs k t → s = t

theorem fill (xs : List V) (k : Nat) (h : k ≤ xs.length) : ∃ s, Feasible xs k s := by
  induction xs generalizing k with
  | nil => have : k = 0 := by simpa using h
           subst k; exact ⟨_, .nil⟩
  | cons x xs ih =>
    cases k with
    | zero => obtain ⟨_,hs⟩ := ih 0 (Nat.zero_le _); exact ⟨_, .skip x hs⟩
    | succ k => obtain ⟨_,hs⟩ := ih k (by simpa using h); exact ⟨_, .take x hs⟩

theorem bound {xs k s} (h : Feasible xs k s) : k ≤ xs.length := by
  induction h <;> simp_all <;> omega

theorem same (xs : List V) (k : Nat) (lo : 0 < k) (hi : k < xs.length)
    (h : fixed xs k) : ∃ v, ∀ x ∈ xs, x = v := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    refine ⟨x, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hy
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨s,hs⟩ := fill (l++r) k (by simp at hi ⊢; omega)
      have ins : ∀ (a b : List V) (n : Nat) (u : V), Feasible (a++b) n u →
          Feasible (a++y::b) n u ∧ Feasible (a++y::b) (n+1) (add y u) := by
        intro a
        induction a with
        | nil => intro b n u f; exact ⟨.skip y f, .take y f⟩
        | cons z a ih =>
          intro b n u f
          simp only [List.cons_append] at *
          cases f with
          | skip _ g => exact ⟨.skip z (ih _ _ _ g).1, .skip z (ih _ _ _ g).2⟩
          | take _ g =>
            refine ⟨.take z (ih _ _ _ g).1, ?_⟩
            rw [show ∀ w, add y (add z w) = add z (add y w) from by
              intro w; funext i; simp [add]; omega]
            exact .take z (ih _ _ _ g).2
      obtain ⟨f,g⟩ := ins l r k s hs
      have e := h _ _ (.skip x g) (.take x f)
      funext i
      have ee := congrFun e i; simp [add] at ee; omega

def can : Nat → List V → Nat → Prop
  | 0,xs,k => fixed xs k
  | t+1,xs,k => fixed xs k ∨ ∃ (l r : List V) (x : V), xs = l++x::r ∧
    (k ≤ (l++r).length → can t (l++r) k) ∧
    (0 < k → can t (l++r) (k-1))

noncomputable def cost (xs : List V) (v : V) := by classical exact xs.countP (fun x => decide (x ≠ v))

theorem enough (xs : List V) (v : V) (k : Nat) (h : cost xs v = 0) : fixed xs k := by
  classical
  have f : ∀ (a : List V) (n : Nat) (s : V), Feasible a n s → cost a v = 0 →
      ∀ i, s i = n * v i := by
    intro a n s g
    induction g with
    | nil => simp [zero]
    | skip x _ ih => simp [cost,List.countP_cons] at *; grind
    | take x _ ih =>
      simp [cost,List.countP_cons,add,Int.add_mul] at *
      grind
  intro s t a b
  funext i
  exact (f xs k s a h i).trans (f xs k t b h i).symm

theorem necessary (t : Nat) (xs : List V) (k : Nat) (lo : 0 < k) (hi : k < xs.length)
    (h : can t xs k) : ∃ v, cost xs v ≤ t := by
  classical
  have stop : ∀ (a : List V) (n u : Nat), 0 < n → n < a.length → fixed a n → ∃ v, cost a v ≤ u := by
    intro a n u h1 h2 g
    obtain ⟨v,hv⟩ := same a n h1 h2 g
    refine ⟨v, ?_⟩
    clear g h2
    induction a with
    | nil => simp [cost]
    | cons x a ih =>
      simp only [List.forall_mem_cons] at hv
      specialize ih hv.2
      simp [cost,hv.1] at ih ⊢; exact ih
  induction t generalizing xs k with
  | zero => exact stop _ _ _ lo hi h
  | succ t ih =>
    rw [can] at h
    rcases h with g | ⟨l,r,x,rfl,a,b⟩
    · exact stop _ _ _ lo hi g
    simp only [List.length_append,List.length_cons] at *
    by_cases small : l.length + r.length ≤ 1
    · refine ⟨x, ?_⟩
      unfold cost
      rw [List.countP_append,List.countP_cons]
      simp
      exact Nat.le_trans (Nat.add_le_add (List.countP_le_length ..) (List.countP_le_length ..)) (by omega)
    have step : ∃ v, cost (l++r) v ≤ t := by
      by_cases lt : k < l.length + r.length
      · exact ih _ k lo (by simp; omega) (a (by omega))
      · exact ih _ (k-1) (by omega) (by simp; omega) (b lo)
    obtain ⟨v,hv⟩ := step
    refine ⟨v, ?_⟩
    simp only [cost,List.countP_append,List.countP_cons] at hv ⊢
    split <;> omega

theorem sufficient (t : Nat) (xs : List V) (v : V) (k : Nat) (h : cost xs v ≤ t) :
    can t xs k := by
  classical
  induction t generalizing xs k with
  | zero => exact enough xs v k (by omega)
  | succ t ih =>
    rw [can]
    by_cases z : cost xs v = 0
    · exact Or.inl (enough xs v k z)
    have other : ∃ x ∈ xs, x ≠ v := by
      apply Classical.byContradiction
      intro no
      have f : ∀ x ∈ xs, x = v := fun x hx => Classical.byContradiction fun ne => no ⟨x,hx,ne⟩
      clear no
      apply z
      clear h z
      induction xs with
      | nil => rfl
      | cons x xs i =>
        simp only [List.forall_mem_cons] at f
        specialize i f.2
        simp [cost,f.1] at i ⊢
        exact i
    obtain ⟨x,hx,ne⟩ := other
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
    have b : cost (l++r) v ≤ t := by
      simp [cost,List.countP_append,ne] at h ⊢
      omega
    exact Or.inr ⟨l,r,x,rfl,fun _ => ih _ _ b,fun _ => ih _ _ b⟩

theorem sharp (t : Nat) (xs : List V) (k : Nat) (lo : 0 < k) (hi : k < xs.length) :
    can t xs k ↔ ∃ v, cost xs v ≤ t :=
  ⟨necessary t xs k lo hi, fun ⟨v,h⟩ => sufficient t xs v k h⟩
#print axioms sharp
end SharedAudit
