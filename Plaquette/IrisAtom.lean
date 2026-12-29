module

public import Plaquette.IrisHam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Square symmetry swaps the two auxiliaries and the two molecular orientations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

namespace Sevenfold
open Molecule


def swapCopy (m : ℕ) : Copy m ≃ Copy m :=
  (Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not).prodCongr (Equiv.refl _)

def atomic (b : Bool) : Atom ≃ Atom := (turn b).sumCongr (Equiv.swap 0 1)

def rotate (r m : ℕ) (b : Bool) : Orb r m ≃ Orb r m :=
  (Equiv.refl _).prodCongr ((swapCopy m).prodCongr (atomic b))

theorem offset_swap (b : Bool) (μ α : ℝ) (i : Atom) :
    offset μ α (atomic b i) = -offset μ α i := by
  rcases i with i|i
  · have h : B (turn b i) = !B i := by revert b i;decide
    change pm (B (turn b i)) * μ = -(pm (B i) * μ)
    rw [h]
    cases B i <;> simp [pm]
  change offset μ α (.inr (Equiv.swap 0 1 i)) = _
  fin_cases i <;> norm_num [offset,pm,Equiv.swap_apply_def]

theorem potential (U d μ t α g C ν : ℝ) (b : Bool) (i : Orb r m) :
    let G := model r m U d μ t α g C ν
    G.potential (rotate r m b i) = G.potential i := by
  rcases i with ⟨z,⟨s,j⟩,a⟩
  change -U/2 + pm (!s) * offset μ α (atomic b a) - ν*g^2 =
    -U/2 + pm s * offset μ α a - ν*g^2
  rw [offset_swap]
  cases s <;> simp [pm]

end Sevenfold

end Iris
end Plaquette
