module

public import Plaquette.FlintNode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Inside one primitive cell the orientation of a nonzero link cannot be reversed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Flint
open Square Result Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {g U : ℝ}

def points (s t : Orb r m) :=
  rank s.1 < rank t.1 ∨
  s.1 = t.1 ∧ (s.2.1.1 = false ∧ t.2.1.1 = true ∨ s.2.1 = t.2.1 ∧ t.2.2 = s.2.2+1)

theorem oriented (e : Inside r m q) (h : (inside 0 g 1 e).2.2 ≠ 0) :
    points (inside 0 g 1 e).1 (inside 0 g 1 e).2.1 := by
  rcases e with ⟨z,a,j|k⟩ | ⟨z,i,j,v⟩ | ⟨b,i,a,s,j,v⟩
  · exact Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
  · exact (h rfl).elim
  · exact Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
  exact Or.inl (strict b i)

theorem no_return {s t : Orb r m} (h : points s t) (g : points t s) : False := by
  rcases h with h|⟨h,h'⟩
  · rcases g with g|⟨g,_⟩
    · exact h.not_ge g.le
    exact h.ne (congrArg rank g.symm)
  rcases g with g|⟨_,g'⟩
  · exact g.ne (congrArg rank h.symm)
  rcases h' with ⟨hs,ht⟩|⟨he,hj⟩ <;> rcases g' with ⟨hs',ht'⟩|⟨he',hj'⟩
  · simp [hs] at ht'
  · rw [he',hs] at ht;cases ht
  · rw [he,hs'] at ht';cases ht'
  have hn : ∀ k : Fin 4, k ≠ k+1+1 := by decide
  exact hn _ (hj'.trans (congrArg (· + 1) hj))

end Flint
end Plaquette
