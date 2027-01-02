import Mathlib.Tactic.Linarith
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Coupling
variable {I A : Type}

-- A includes idle ticks, continuation ticks and eviction choices.
-- launch extracts only the first-turn start, if any.
def awake (launch : A → Option I) (D : ℕ) (run : ℕ → A) (i : I) (t : ℕ) :=
  ∃ k, launch (run k) = some i ∧ k+1+D ≤ t

def view (launch : A → Option I) (D : ℕ) (run : ℕ → A)
    (delta : I → ℕ) (t : ℕ) (i : I) (d : ℕ) :=
  awake launch D run i t ∧ delta i = d

-- Same random tape. All other state can be derived from actions and
-- the history of revealed second increments.
def causal (launch : A → Option I) (D : ℕ) (x y : ℕ → A) (f g : I → ℕ) :=
  ∀ t, (∀ k < t, x k = y k) →
    (∀ k ≤ t, ∀ i d, view launch D x f k i d ↔ view launch D y g k i d) →
    x t = y t

def first (launch : A → Option I) (x : ℕ → A) (i : I) (t : ℕ) :=
  launch (x t) = some i ∧ ∀ k < t, launch (x k) ≠ some i

theorem indistinguishable (launch : A → Option I) (D : ℕ) (x y : ℕ → A)
    (f g : I → ℕ) (i j : I) (s u : ℕ)
    (policy : causal launch D x y f g)
    (same : ∀ v, v ≠ i → v ≠ j → f v = g v)
    (left : first launch x i s) (right : first launch x j u)
    (early : u < s+1+D) :
    ∀ t ≤ u, x t = y t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    have prior : ∀ k < t, x k = y k := fun k h => ih k h (by omega)
    apply policy t prior
    intro k hk v d
    have eq : awake launch D x v k ↔ awake launch D y v k := by
      constructor
      · rintro ⟨a,ha,le⟩
        exact ⟨a,by rw [← prior a (by omega)]; exact ha,le⟩
      · rintro ⟨a,ha,le⟩
        exact ⟨a,by rw [prior a (by omega)]; exact ha,le⟩
    unfold view
    rw [← eq]
    by_cases live : awake launch D x v k
    · obtain ⟨a,ha,le⟩ := live
      have vi : v ≠ i := by
        intro e
        exact left.2 a (by omega) (by rw [← e]; exact ha)
      have vj : v ≠ j := by
        intro e
        exact right.2 a (by omega) (by rw [← e]; exact ha)
      rw [same v vi vj]
    · simp [live]

-- Under no resync, when an exceptional session executes its second
-- turn, a peer already launched and not yet finished consumes one slot.
theorem forced (launch : A → Option I) (D B C T : ℕ) (x y : ℕ → A)
    (f g : I → ℕ) (i j : I) (s u a b : ℕ)
    (policy : causal launch D x y f g)
    (same : ∀ v, v ≠ i → v ≠ j → f v = g v)
    (left : first launch x i s) (right : first launch x j u)
    (order : s < u) (early : u < s+1+D)
    (waitI : ∀ k, launch (y k) = some i → k+1+D ≤ a)
    (waitJ : ∀ k, launch (y k) = some j → k+1+D ≤ b)
    (held : I → ℕ → ℕ) (spilled : I → Prop)
    (restore : ∀ v, spilled v → C ≤ T)
    (keepI : ∀ k, launch (y k) = some i → ∀ t, k < t → t ≤ a →
      ¬ spilled i → 1 ≤ held i t)
    (keepJ : ∀ k, launch (y k) = some j → ∀ t, k < t → t ≤ b →
      ¬ spilled j → 1 ≤ held j t)
    (largeI : 1 + g i = B) (largeJ : 1 + g j = B)
    (capI : 1 + g i + held j a ≤ B)
    (capJ : 1 + g j + held i b ≤ B) :
    C ≤ T := by
  have agree := indistinguishable launch D x y f g i j s u policy same left right early
  have yi : launch (y s) = some i := by rw [← agree s order.le]; exact left.1
  have yj : launch (y u) = some j := by rw [← agree u le_rfl]; exact right.1
  have wa := waitI s yi
  have wb := waitJ u yj
  by_contra! h
  rcases le_total a b with l|l
  · have := keepJ u yj a (by omega) l (fun e => (not_le.mpr h) (restore j e))
    omega
  · have := keepI s yi b (by omega) l (fun e => (not_le.mpr h) (restore i e))
    omega
theorem overlap (D T : ℕ) (starts : List (I × ℕ))
    (ordered : starts.Pairwise (fun a b => a.2 < b.2))
    (done : ∀ a ∈ starts, a.2+1+D ≤ T)
    (quick : T < starts.length*D) :
    ∃ a ∈ starts, ∃ b ∈ starts, a.2 < b.2 ∧ b.2 < a.2+1+D := by
  by_contra! h
  have aux : ∀ l : List (I × ℕ), (∀ a ∈ l, a ∈ starts) →
      l.Pairwise (fun a b => a.2 < b.2) →
      ∀ t, t ≤ T → (∀ a ∈ l, t ≤ a.2) → t+l.length*(D+1) ≤ T := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro sub ord t ht lo
      obtain ⟨firstLt,tail⟩ := List.pairwise_cons.mp ord
      have m := sub x (by simp)
      have inTail : ∀ a ∈ xs, a ∈ starts := fun a ha => sub a (by simp [ha])
      have b := ih inTail tail (x.2+1+D) (done x m)
        (fun a ha => h x m a (inTail a ha) (firstLt a ha))
      have a := lo x (by simp)
      rw [List.length_cons,Nat.add_mul,one_mul]
      omega
  have e := aux starts (fun _ h => h) ordered 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  rw [Nat.mul_add,mul_one] at e
  omega

structure PairWorld (launch : A → Option I) (D B C : ℕ) (x : ℕ → A)
    (f : I → ℕ) (i j : I) where
  run : ℕ → A
  delta : I → ℕ
  finish : ℕ
  a : ℕ
  b : ℕ
  held : I → ℕ → ℕ
  spilled : I → Prop
  policy : causal launch D x run f delta
  same : ∀ v, v ≠ i → v ≠ j → f v = delta v
  waitI : ∀ k, launch (run k) = some i → k+1+D ≤ a
  waitJ : ∀ k, launch (run k) = some j → k+1+D ≤ b
  restore : ∀ v, spilled v → C ≤ finish
  keepI : ∀ k, launch (run k) = some i → ∀ t, k < t → t ≤ a →
    ¬ spilled i → 1 ≤ held i t
  keepJ : ∀ k, launch (run k) = some j → ∀ t, k < t → t ≤ b →
    ¬ spilled j → 1 ≤ held j t
  largeI : 1 + delta i = B
  largeJ : 1 + delta j = B
  capI : 1 + delta i + held j a ≤ B
  capJ : 1 + delta j + held i b ≤ B

theorem dichotomy (launch : A → Option I) (D B C T : ℕ) (x : ℕ → A)
    (f : I → ℕ) (starts : List (I × ℕ))
    (ordered : starts.Pairwise (fun a b => a.2 < b.2))
    (done : ∀ a ∈ starts, a.2+1+D ≤ T)
    (events : ∀ a ∈ starts, first launch x a.1 a.2)
    (world : ∀ i j, i ≠ j → PairWorld launch D B C x f i j) :
    starts.length*D ≤ T ∨ ∃ i j, ∃ ne : i ≠ j, C ≤ (world i j ne).finish := by
  by_cases h : starts.length*D ≤ T
  · exact Or.inl h
  obtain ⟨a,ha,b,hb,lt,early⟩ := overlap D T starts ordered done (lt_of_not_ge h)
  have left := events a ha
  have right := events b hb
  have ne : a.1 ≠ b.1 := by
    intro eq
    exact right.2 a.2 lt (left.1.trans (congrArg some eq))
  let w := world a.1 b.1 ne
  exact Or.inr ⟨a.1,b.1,ne,forced launch D B C w.finish x w.run f w.delta a.1 b.1
    a.2 b.2 w.a w.b w.policy w.same left right lt early w.waitI w.waitJ
    w.held w.spilled w.restore w.keepI w.keepJ w.largeI w.largeJ w.capI w.capJ⟩

end Coupling
#print axioms Coupling.forced
#print axioms Coupling.overlap
#print axioms Coupling.dichotomy
