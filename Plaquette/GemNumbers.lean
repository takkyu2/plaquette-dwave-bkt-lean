module

public import Plaquette.GemFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A product over cells suffices for the common two- and three-dimensional trial energy. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Gem
open Plaquette.Cellar (Corner pack Separate pack_commute trace_peel tracial)
open Crown
open scoped Kronecker
variable {κ V : Type} [Fintype κ] [DecidableEq κ] [Fintype V]
    {L R : Rep κ} {l : Levels}

def coherence := 0.8*Real.sqrt 0.34

theorem coherence_sq : coherence * coherence = 0.2176 := by
  unfold coherence
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.34)]

theorem mean_values (a : Bool) : mean a up = coherence ∧ mean a down = coherence ∧ mean a axial = 0 := by
  cases a <;> simp [mean,cost,coherence,dotProduct,mulVec,kroneckerMap_apply,
    up,down,axial,diagonal_apply,Fintype.sum_prod_type,Matrix.single_apply,amp,
    poleBit,Matrix.one_apply] <;> constructor
  all_goals ring

theorem home_values :
    cost up down + cost down up = 0.68 ∧ cost axial axial = -0.09 := by
  simp [cost,dotProduct,mulVec,kroneckerMap_apply,up,down,axial,diagonal_apply,
    Fintype.sum_prod_type,Matrix.single_apply,amp,poleBit]
  constructor <;> nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.34)]

end Gem
end Mol
end Plaquette
