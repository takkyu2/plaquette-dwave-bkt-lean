module

public import Plaquette.PetalTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! The local Hubbard repulsion, potential differences, diagonal bonds and arms transform together. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

namespace Solid
variable {d N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Twin
open Spec.Dimer
open Spec.Crystal (Grid)
open scoped Plaquette.Seven
variable (b : Bool) (u : Index n d) (x : Grid n d)

theorem count_at (i : Fin 7) :
    moveBy (across b n d) (countAt u i) = countAt (other n d u) (sites b i) := by
  simp only [countAt,map_add,number_at]

theorem local_at :
    moveBy (across b n d) (Spec.Dimer.onsite u) = Spec.Dimer.onsite (other n d u) := by
  rw [Spec.Dimer.onsite,map_sum,Spec.Dimer.onsite]
  apply Fintype.sum_equiv (sites b)
  intro i
  simp only [map_sub,map_smul,map_mul,number_at,count_at]

theorem hop_at (i j : Fin 7) (s : Bool) :
    moveBy (across b n d) (Spec.hop Spec.order (u,slot i s) (u,slot j s)) =
      Spec.hop Spec.order (other n d u,slot (sites b i) s) (other n d u,slot (sites b j) s) := by
  rw [← sends,← sends]
  exact hopping (across b n d) _ _

theorem line_at (i j : Fin 7) :
    moveBy (across b n d) (line u i j) = line (other n d u) (sites b i) (sites b j) := by
  simp only [line,Spec.both,map_neg,map_add,transposeBy,map_sum,hop_at]

theorem backwards (i j : Fin 7) : line u i j = line u j i := by
  simp only [line,Spec.both,Spec.hop,transpose_sum,transpose_mul,transpose_transpose]
  rw [add_comm]

end Twin
end Solid
end Iris
end Plaquette
