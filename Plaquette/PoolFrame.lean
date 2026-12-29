module

public import Plaquette.TurnNote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Represent the symmetries by a relabeling of the elementary input choices. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

variable {u v : Bond n} {w : Word n} {c : Bool}

structure Acts (F : Pool n α) (p : Picture n) (s z : ℝ) (σ : Equiv.Perm α) : Prop where
  allowed : σ.finsetCongr F.list = F.list
  place : ∀ i, F.label (σ i) = p.label (F.label i)
  gate : Preserves σ F.gate
  degree : ∀ i ∈ F.list, F.degree (σ i) = F.degree i
  coeff : ∀ i ∈ F.list, F.wt z (σ i) = p.value (F.wt z i)
  motion : ∀ i ∈ F.list, key s (F.value (σ i)) = p.stamp (key s (F.value i))
  current : ∀ i ∈ F.list, (F.value (σ i)).1 = turn p (F.value i).1

def HasAction (F : Pool n α) (p : Picture n) (s z : ℝ) := ∃ σ, F.Acts p s z σ

theorem HasAction.named (h : F.HasAction π₀ s z) :
    ∃ σ, Rename s F.gate F.label F.list F.value (F.wt z) F.degree π₀ σ := by
  obtain ⟨σ,h⟩ := h
  refine ⟨σ,h.allowed,h.place,h.gate,h.degree,h.coeff,h.motion,?_⟩
  intro i hi j hj
  rw [h.current _ hi,h.current _ hj,turn_gram]

theorem HasAction.join (a : F.HasAction π₀ s z) (b : G.HasAction π₀ s z) :
    (F.join G).HasAction π₀ s z := by
  obtain ⟨σ,h⟩ := a
  obtain ⟨τ,g⟩ := b
  refine ⟨σ.sumCongr τ,?_,?_,?_,?_,?_,?_,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := (σ.sumCongr τ).surjective y
    rw [pass_mem]
    rcases x with i|j
    · have hh := (pass_mem σ i F.list).symm
      rw [h.allowed] at hh
      simpa [Pool.join] using hh
    have hh := (pass_mem τ j G.list).symm
    rw [g.allowed] at hh
    simpa [Pool.join] using hh
  · rintro (i|j)
    · exact h.place _
    exact g.place _
  · rintro (i|i) (j|j)
    · exact h.gate _ _
    · exact Iff.rfl
    · exact Iff.rfl
    exact g.gate _ _
  · rintro (i|j) hi
    · exact h.degree i (by simpa [Pool.join] using hi)
    exact g.degree j (by simpa [Pool.join] using hi)
  · rintro (i|j) hi
    · exact h.coeff i (by simpa [Pool.join] using hi)
    exact g.coeff j (by simpa [Pool.join] using hi)
  · rintro (i|j) hi
    · exact h.motion i (by simpa [Pool.join] using hi)
    exact g.motion j (by simpa [Pool.join] using hi)
  rintro (i|j) hi
  · exact h.current i (by simpa [Pool.join] using hi)
  exact g.current j (by simpa [Pool.join] using hi)

end Pool

end Seed
end Plaquette
