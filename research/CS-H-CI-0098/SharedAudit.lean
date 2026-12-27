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

-- P specifies all possible residual counts. Impossible branches are vacuous.
def settled (xs : List V) (P : Nat → Prop) :=
  ∀ n m s u, P n → P m → Feasible xs n s → Feasible xs m u → s = u

def audit : Nat → List V → (Nat → Prop) → Prop
  | 0,xs,P => settled xs P
  | t+1,xs,P => settled xs P ∨ ∃ (l r : List V) (x : V), xs = l++x::r ∧
    audit t (l++r) P ∧ audit t (l++r) (fun n => P (n+1))

theorem rigid (xs : List V) (P : Nat → Prop) (k : Nat)
    (a : P k) (b : P (k+1)) (h : k < xs.length) (g : settled xs P) :
    cost xs zero = 0 := by
  classical
  have all : ∀ y ∈ xs, y = zero := by
    intro y hy
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hy
    obtain ⟨s,hs⟩ := fill (l++r) k (by simp at h ⊢; omega)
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
    obtain ⟨f,d⟩ := ins l r k s hs
    have e := g _ _ _ _ a b f d
    funext i
    have ee := congrFun e i
    simp [add,zero] at ee ⊢
    omega
  clear h g
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at all
    specialize ih all.2
    simp [cost,all.1] at ih ⊢
    exact ih

theorem lower (t : Nat) (xs : List V) (P : Nat → Prop) (k : Nat)
    (a : P k) (b : P (k+1)) (h : k < xs.length) (g : audit t xs P) :
    cost xs zero ≤ t := by
  induction t generalizing xs P k with
  | zero => exact Nat.le_of_eq (rigid xs P k a b h g)
  | succ t ih =>
    rw [audit] at g
    rcases g with stop | ⟨l,r,x,rfl,u,v⟩
    · rw [rigid xs P k a b h stop]; omega
    have step : cost (l++r) zero ≤ t := by
      simp at h
      by_cases lt : k < l.length + r.length
      · exact ih _ P k a b (by simp; omega) u
      by_cases e : k = 0
      · have f : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        have d : r = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [f,d,cost]
      cases k with
      | zero => contradiction
      | succ n => exact ih _ (fun j => P (j+1)) n a b (by simp; omega) v
    classical
    simp only [cost,List.countP_append,List.countP_cons] at step ⊢
    split <;> omega

theorem constant (xs : List V) (P : Nat → Prop) (h : cost xs zero = 0) :
    settled xs P := by
  classical
  have f : ∀ (l : List V) n s, Feasible l n s → cost l zero = 0 → s = zero := by
    intro l n s g
    induction g with
    | nil => simp
    | skip x _ ih => simp [cost,List.countP_cons] at *; grind
    | take x _ ih =>
      have ez : add zero zero = zero := by funext i; simp [add,zero]
      simp [cost,List.countP_cons] at *
      grind
  intro n m s u _ _ a b
  exact (f xs n s a h).trans (f xs m u b h).symm

theorem upper (t : Nat) (xs : List V) (P : Nat → Prop) (h : cost xs zero ≤ t) :
    audit t xs P := by
  classical
  induction t generalizing xs P with
  | zero => exact constant xs P (by omega)
  | succ t ih =>
    rw [audit]
    by_cases z : cost xs zero = 0
    · exact Or.inl (constant xs P z)
    have other : ∃ x ∈ xs, x ≠ zero := by
      apply Classical.byContradiction
      intro no
      have f : ∀ x ∈ xs, x = zero := fun x hx => Classical.byContradiction fun ne => no ⟨x,hx,ne⟩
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
    have b : cost (l++r) zero ≤ t := by
      simp [cost,List.countP_append,ne] at h ⊢
      omega
    exact Or.inr ⟨l,r,x,rfl,ih _ _ b,ih _ _ b⟩

theorem adjacent (t : Nat) (xs : List V) (P : Nat → Prop) (k : Nat)
    (a : P k) (b : P (k+1)) (h : k < xs.length) :
    audit t xs P ↔ cost xs zero ≤ t :=
  ⟨lower t xs P k a b h, upper t xs P⟩
def spaced (P : Nat → Prop) (d : Nat) :=
  ∀ i j, P i → P j → i < j → i+d ≤ j

theorem known (xs : List V) (v : V) (P : Nat → Prop) (d : Nat)
    (h : cost xs v = 0) (gap : spaced P d) (sm : xs.length < d) : settled xs P := by
  intro i j s u a b f g
  have hi := bound f
  have hj := bound g
  have eq : i = j := by
    have := gap i j a b
    have := gap j i b a
    omega
  subst j
  exact enough xs v i h _ _ f g

theorem plan (t : Nat) (xs : List V) (v : V) (P : Nat → Prop) (d : Nat)
    (pos : 0 < d) (gap : spaced P d) (sm : xs.length < d+t) (h : cost xs v ≤ t) :
    audit t xs P := by
  classical
  induction t generalizing xs P with
  | zero => exact known xs v P d (by omega) gap (by omega)
  | succ t ih =>
    rw [audit]
    by_cases short : xs.length < d ∧ cost xs v = 0
    · exact Or.inl (known xs v P d short.2 gap short.1)
    have pick : ∃ (l r : List V) (x : V), xs = l++x::r ∧ cost (l++r) v ≤ t := by
      by_cases z : cost xs v = 0
      · cases xs with
        | nil => simp [pos,z] at short
        | cons x xs =>
          refine ⟨[],xs,x,rfl,?_⟩
          simp only [cost,List.countP_cons,List.nil_append] at z ⊢
          split at z <;> omega
      have other : ∃ x ∈ xs, x ≠ v := by
        apply Classical.byContradiction
        intro no
        have f : ∀ x ∈ xs, x = v := fun x hx => Classical.byContradiction fun ne => no ⟨x,hx,ne⟩
        clear no
        apply z
        clear h z short sm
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
      exact ⟨l,r,x,rfl,b⟩
    obtain ⟨l,r,x,rfl,b⟩ := pick
    have len : (l++r).length < d+t := by simp at sm ⊢; omega
    refine Or.inr ⟨l,r,x,rfl,ih _ P gap len b,ih _ _ ?_ len b⟩
    intro i j a c lt
    have := gap (i+1) (j+1) a c (by omega)
    omega

theorem restrictCount (t : Nat) (xs : List V) (P : Nat → Prop) (k : Nat)
    (a : P k) (g : audit t xs P) : can t xs k := by
  induction t generalizing xs P k with
  | zero => exact fun s u => (show settled xs P from g) k k s u a a
  | succ t ih =>
    rw [audit] at g
    rw [can]
    rcases g with f | ⟨l,r,x,rfl,u,v⟩
    · exact Or.inl (fun s w => f k k s w a a)
    refine Or.inr ⟨l,r,x,rfl,fun _ => ih _ P k a u,fun pos => ?_⟩
    exact ih _ (fun n => P (n+1)) (k-1) (by simpa [Nat.sub_add_cancel pos] using a) v

def separated (xs : List V) (k d : Nat) :=
  ∀ s u, Feasible xs k s → Feasible xs (k+d) u → s ≠ u

theorem embed (l r : List V) (x : V) (n : Nat) (s : V) (g : Feasible (l++r) n s) :
    Feasible (l++x::r) n s ∧ Feasible (l++x::r) (n+1) (add x s) := by
  have ins : ∀ (a b : List V) (n : Nat) (u : V), Feasible (a++b) n u →
      Feasible (a++x::b) n u ∧ Feasible (a++x::b) (n+1) (add x u) := by
    intro a
    induction a with
    | nil => intro b n u f; exact ⟨.skip x f, .take x f⟩
    | cons z a ih =>
      intro b n u f
      simp only [List.cons_append] at *
      cases f with
      | skip _ g => exact ⟨.skip z (ih _ _ _ g).1, .skip z (ih _ _ _ g).2⟩
      | take _ g =>
        refine ⟨.take z (ih _ _ _ g).1, ?_⟩
        rw [show ∀ w, add x (add z w) = add z (add x w) from by
          intro w; funext i; simp [add]; omega]
        exact .take z (ih _ _ _ g).2
  exact ins l r n s g

theorem gapLower (t : Nat) (xs : List V) (P : Nat → Prop) (k d : Nat)
    (a : P k) (b : P (k+d)) (h : k+d ≤ xs.length) (sep : separated xs k d)
    (g : audit t xs P) : xs.length < d+t := by
  have never : ¬ settled xs P := by
    obtain ⟨s,f⟩ := fill xs k (by omega)
    obtain ⟨u,w⟩ := fill xs (k+d) h
    exact fun e => sep s u f w (e _ _ _ _ a b f w)
  induction t generalizing xs P k with
  | zero => exact False.elim (never g)
  | succ t ih =>
    rw [audit] at g
    rcases g with stop | ⟨l,r,x,rfl,u,v⟩
    · contradiction
    have step : (l++r).length < d+t := by
      by_cases small : (l++r).length < d
      · omega
      by_cases fit : k+d ≤ (l++r).length
      · have e : separated (l++r) k d := fun s w f z =>
          sep s w (embed l r x _ _ f).1 (embed l r x _ _ z).1
        apply ih _ P k a b fit e u
        obtain ⟨s,f⟩ := fill (l++r) k (by omega)
        obtain ⟨w,z⟩ := fill (l++r) (k+d) fit
        exact fun q => e s w f z (q _ _ _ _ a b f z)
      cases k with
      | zero => omega
      | succ n =>
        rw [Nat.succ_add] at b h
        have e : separated (l++r) n d := by
          intro s w f z eq
          subst w
          apply sep _ _ (embed l r x _ _ f).2
          · rw [Nat.succ_add]
            exact (embed l r x _ _ z).2
          · rfl
        have le : n+d ≤ (l++r).length := by simp at h ⊢; omega
        apply ih _ (fun m => P (m+1)) n a b le e v
        obtain ⟨s,f⟩ := fill (l++r) n (by omega)
        obtain ⟨w,z⟩ := fill (l++r) (n+d) le
        exact fun q => e s w f z (q _ _ _ _ a b f z)
    simp at step ⊢
    omega

theorem gapSharp (t : Nat) (xs : List V) (P : Nat → Prop) (k d j : Nat)
    (pos : 0 < d) (gap : spaced P d) (a : P k) (b : P (k+d))
    (h : k+d ≤ xs.length) (sep : separated xs k d)
    (c : P j) (lo : 0 < j) (hi : j < xs.length) :
    audit t xs P ↔ xs.length < d+t ∧ ∃ v, cost xs v ≤ t := by
  constructor
  · intro g
    exact ⟨gapLower t xs P k d a b h sep g,
      necessary t xs j lo hi (restrictCount t xs P j c g)⟩
  · rintro ⟨sm,v,hv⟩
    exact plan t xs v P d pos gap sm hv

theorem oddGap (xs : List V) (k d i : Nat) (odd : d % 2 = 1)
    (sign : ∀ x ∈ xs, x i = 1 ∨ x i = -1) : separated xs k d := by
  have parity : ∀ l n s, Feasible l n s → (∀ x ∈ l, x i = 1 ∨ x i = -1) →
      (s i - (n : Int)) % 2 = 0 := by
    intro l n s f
    induction f with
    | nil => simp [zero]
    | skip x _ ih =>
      intro hx
      exact ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    | take x _ ih =>
      intro hx
      specialize ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      have := hx x (by simp)
      simp [add]
      omega
  intro s u f g eq
  subst u
  have := parity xs k s f sign
  have := parity xs (k+d) s g sign
  omega

#print axioms gapSharp
#print axioms oddGap
#print axioms adjacent
end SharedAudit
