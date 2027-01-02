import Mathlib.Data.Finset.Card
-- CS-A-ARCH-0048. Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Codec
open Finset
abbrev Col := Bool × Bool × Bool × Bool
def col (f : Bool → Bool → Bool) : Col :=
  (f false false, f false true, f true false, f true true)
def x := col fun a _ => a
def y := col fun _ b => b
def high := col fun a b => a && b
def low := col fun a b => a && !b
def tail := col fun a b => !a && b
def base : Finset Col := {col (fun _ _ => false),col (fun _ _ => true)}
def raw := insert x (insert y base)
def canonical := insert high (insert low (insert tail base))
def gate (f : Bool → Bool → Bool) (a b : Col) : Col :=
  (f a.1 b.1, f a.2.1 b.2.1, f a.2.2.1 b.2.2.1, f a.2.2.2 b.2.2.2)

inductive Build : Finset Col → Finset Col → ℕ → Prop
| start (s) : Build s s 0
| add {s t k} (prev : Build s t k) {a b} (ha : a ∈ t) (hb : b ∈ t)
    (f : Bool → Bool → Bool) : Build s (insert (gate f a b) t) (k+1)

def Cost (s t : Finset Col) (n : ℕ) := ∃ u, Build s u n ∧ t ⊆ u

theorem lower {s t n} (h : Cost s t n) : (t \ s).card ≤ n := by
  obtain ⟨u,b,e⟩ := h
  have aux : (u \ s).card ≤ n := by
    clear e
    induction b with
    | start => simp
    | @add u k prev a b ha hb f ih =>
      have sub : insert (gate f a b) u \ s ⊆ insert (gate f a b) (u \ s) := by
        intro i h
        simp only [mem_sdiff,mem_insert] at *
        rcases h with ⟨rfl|hi,hn⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hi,hn⟩
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ih 1))
  exact (card_le_card (show t \ s ⊆ u \ s from fun _ h =>
    mem_sdiff.mpr ⟨e (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)).trans aux

theorem sharp :
    (Cost raw canonical 3 ∧ ∀ n, Cost raw canonical n → 3 ≤ n) ∧
    (Cost canonical raw 2 ∧ ∀ n, Cost canonical raw n → 2 ≤ n) := by
  have d1 := Build.add (Build.start raw) (a:=x) (b:=y) (by decide) (by decide) (fun a b => a && b)
  have d2 := Build.add d1 (a:=x) (b:=y) (by decide) (by decide) (fun a b => a && !b)
  have d3 := Build.add d2 (a:=x) (b:=y) (by decide) (by decide) (fun a b => !a && b)
  have e1 := Build.add (Build.start canonical) (a:=high) (b:=low) (by decide) (by decide) (fun a b => a || b)
  have e2 := Build.add e1 (a:=high) (b:=tail) (by decide) (by decide) (fun a b => a || b)
  exact ⟨⟨⟨_,d3,by decide⟩,fun _ h => (show 3 ≤ (canonical \ raw).card by decide).trans (lower h)⟩,
    ⟨⟨_,e2,by decide⟩,fun _ h => (show 2 ≤ (raw \ canonical).card by decide).trans (lower h)⟩⟩
-- Short prefix 1 has exponent 2. Prefixes 00,01 have exponents 0,1.
def altLow := col fun a b => !a && b
def altExtra := col fun a b => a && b
def alt := insert x (insert altLow (insert altExtra base))
theorem reordered :
    (Cost raw alt 2 ∧ ∀ n, Cost raw alt n → 2 ≤ n) ∧
    (Cost alt raw 1 ∧ ∀ n, Cost alt raw n → 1 ≤ n) := by
  have d1 := Build.add (Build.start raw) (a:=x) (b:=y) (by decide) (by decide) (fun a b => !a && b)
  have d2 := Build.add d1 (a:=x) (b:=y) (by decide) (by decide) (fun a b => a && b)
  have e := Build.add (Build.start alt) (a:=altLow) (b:=altExtra) (by decide) (by decide) (fun a b => a || b)
  exact ⟨⟨⟨_,d2,by decide⟩,fun _ h => (show 2 ≤ (alt \ raw).card by decide).trans (lower h)⟩,
    ⟨⟨_,e,by decide⟩,fun _ h => (show 1 ≤ (raw \ alt).card by decide).trans (lower h)⟩⟩
end Codec
#print axioms Codec.sharp
#print axioms Codec.reordered
