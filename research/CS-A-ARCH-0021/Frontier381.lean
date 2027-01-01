import Init
namespace Frontier
variable {T : Type}
structure Profile (T : Type) where
  value : Nat
  load : T → Nat

def dominates (p q : Profile T) :=
  q.value ≤ p.value ∧ ∀ t, p.load t ≤ q.load t

def merge (p q : Profile T) : Profile T :=
  ⟨max p.value q.value, fun t => min (p.load t) (q.load t)⟩

def add (p q : Profile T) : Profile T :=
  ⟨p.value+q.value, fun t => p.load t+q.load t⟩

def fits (p : Profile T) (cap : T → Nat) := ∀ t, p.load t ≤ cap t

theorem envelope (p q : Profile T) :
    dominates (merge p q) p ∧ dominates (merge p q) q := by
  exact ⟨⟨Nat.le_max_left _ _, fun _ => Nat.min_le_left _ _⟩,
    ⟨Nat.le_max_right _ _, fun _ => Nat.min_le_right _ _⟩⟩

theorem extension {p q : Profile T} (h : dominates p q)
    (suffix : Profile T) (cap : T → Nat) (ok : fits (add q suffix) cap) :
    fits (add p suffix) cap ∧ dominates (add p suffix) (add q suffix) := by
  have hl : ∀ t, (add p suffix).load t ≤ (add q suffix).load t :=
    fun t => Nat.add_le_add_right (h.2 t) _
  exact ⟨fun t => Nat.le_trans (hl t) (ok t), Nat.add_le_add_right h.1 _, hl⟩

theorem restrict {U : Type} {p q : Profile T} (h : dominates p q) (keep : U → T) :
    dominates (T:=U) ⟨p.value,p.load ∘ keep⟩ ⟨q.value,q.load ∘ keep⟩ :=
  ⟨h.1,fun u => h.2 (keep u)⟩
#print axioms envelope
#print axioms extension
#print axioms restrict
end Frontier
