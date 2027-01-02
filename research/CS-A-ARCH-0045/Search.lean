import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Basic
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0045.
namespace Escape
variable {E : Type} [DecidableEq E]
def advance (x : E) : List E → List E
  | [] => []
  | y::ys => if x = y then ys else y::ys

theorem greedy (r w : List E) (x : E) :
    r.Sublist (x::w) ↔ (advance x r).Sublist w := by
  cases r with
  | nil => simp [advance]
  | cons y ys =>
    by_cases e : x = y
    · subst y
      simp [advance]
    · rw [List.sublist_cons_iff]
      simp [advance,e,Ne.symm e]

def serves (G : List (List (List E))) (w : List E) :=
  ∀ g ∈ G, ∃ r ∈ g, List.Sublist r w

theorem residual (G : List (List (List E))) (w : List E) (x : E) :
    serves G (x::w) ↔ serves (G.map (List.map (advance x))) w := by
  simp only [serves,List.forall_mem_map,greedy]
  constructor
  · intro h g hg
    obtain ⟨r,hr,e⟩ := h g hg
    exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,e⟩
  · intro h g hg
    obtain ⟨r,hr,e⟩ := h g hg
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact ⟨v,hv,e⟩

abbrev Groups (E : Type) := List (List (List E))
def finished (G : Groups E) := G.all fun g => g.contains []
def search : ℕ → Groups E → List E → Bool
  | 0, G, _ => finished G
  | n+1, G, cap => finished G || cap.any fun x =>
      search n (G.map (List.map (advance x))) (cap.erase x)

theorem done (G : Groups E) : finished G = true ↔ serves G [] := by
  simp [finished,serves]

theorem exactSearch (n : ℕ) (G : Groups E) (cap : List E) :
    search n G cap = true ↔ ∃ w, w.length ≤ n ∧ List.Subperm w cap ∧ serves G w := by
  induction n generalizing G cap with
  | zero =>
    simp [search,done]
  | succ n ih =>
    rw [search,Bool.or_eq_true,done,List.any_eq_true]
    constructor
    · rintro (e|⟨x,hx,h⟩)
      · exact ⟨[],by simp,List.nil_subperm,e⟩
      obtain ⟨w,l,c,s⟩ := (ih _ _).mp h
      exact ⟨x::w,by simpa using l,((List.subperm_cons x).mpr c).trans
        (List.perm_cons_erase hx).symm.subperm,(residual G w x).mpr s⟩
    · rintro ⟨w,l,c,s⟩
      cases w with
      | nil => exact Or.inl s
      | cons x w =>
        have hx := c.subset List.mem_cons_self
        refine Or.inr ⟨x,hx,(ih _ _).mpr ⟨w,by simpa using l,?_,(residual G w x).mp s⟩⟩
        exact (List.subperm_cons x).mp (c.trans (List.perm_cons_erase hx).subperm)

theorem budget (G : Groups E) (cap : List E) :
    search cap.length G cap = true ↔
    ∃ w, (∀ x, List.count x w ≤ cap.count x) ∧ serves G w := by
  rw [exactSearch]
  constructor
  · rintro ⟨w,_,c,s⟩
    exact ⟨w,List.subperm_iff_count.mp c,s⟩
  · rintro ⟨w,c,s⟩
    have h := List.subperm_iff_count.mpr c
    exact ⟨w,h.length_le,h,s⟩
def accepts (G : Groups E) (cap : ℕ → List E) (k : ℕ) :=
  search (cap k).length G (cap k) = true

theorem minimum (G : Groups E) (cap : ℕ → List E)
    (growth : ∀ i j, i ≤ j → ∀ x, (cap i).count x ≤ (cap j).count x)
    (possible : ∃ k, accepts G cap k) :
    ∃ k, ∀ j, accepts G cap j ↔ k ≤ j := by
  classical
  refine ⟨Nat.find possible,fun j => ⟨fun h => Nat.find_min' possible h,?_⟩⟩
  intro le
  obtain ⟨w,c,s⟩ := (budget G _).mp (Nat.find_spec possible)
  exact (budget G _).mpr ⟨w,fun x => Nat.le_trans (c x) (growth _ _ le x),s⟩

theorem missing (G : Groups E) (cap : List E) (h : [] ∈ G) :
    search cap.length G cap = false := by
  cases e : search cap.length G cap with
  | false => rfl
  | true =>
    obtain ⟨_,_,s⟩ := (budget G cap).mp e
    obtain ⟨r,hr,_⟩ := s [] h
    simp at hr
def assigned (G : Groups E) (cap : List E) :=
  ∃ slots : List (E × ℕ), (slots.map Prod.fst).Subperm cap ∧
    (slots.map Prod.snd).Pairwise (· < ·) ∧
    ∀ g ∈ G, ∃ path : List (E × ℕ), path.Sublist slots ∧
      path.map Prod.fst ∈ g ∧ (path.map Prod.snd).Pairwise (· < ·)

theorem hardware (G : Groups E) (cap : List E) :
    search cap.length G cap = true ↔ assigned G cap := by
  rw [budget]
  constructor
  · rintro ⟨w,c,s⟩
    let slots := w.zip (List.range w.length)
    have a : slots.map Prod.fst = w := List.map_fst_zip (by simp)
    have b : slots.map Prod.snd = List.range w.length := List.map_snd_zip (by simp)
    have order : (slots.map Prod.snd).Pairwise (· < ·) := by
      rw [b]
      exact List.pairwise_lt_range
    refine ⟨slots,by rw [a]; exact List.subperm_iff_count.mpr c,order,?_⟩
    intro g hg
    obtain ⟨r,hr,h⟩ := s g hg
    rw [← a] at h
    obtain ⟨p,hp,rfl⟩ := List.sublist_map_iff.mp h
    exact ⟨p,hp,hr,order.sublist (hp.map Prod.snd)⟩
  · rintro ⟨slots,c,_,h⟩
    refine ⟨_,List.subperm_iff_count.mp c,?_⟩
    intro g hg
    obtain ⟨p,hp,hr,_⟩ := h g hg
    exact ⟨_,hr,hp.map Prod.fst⟩
end Escape
#print axioms Escape.hardware
#print axioms Escape.minimum
