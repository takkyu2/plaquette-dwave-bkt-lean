module

public import Plaquette.SailFront
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The complex boundary term is the original real hopping plus the two conjugate phase increments. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


open Surface.Phase Filter Topology

open NormedSpace

variable (S : Solid n) (g : ℝ) (a : Fin n) (b : Cycle d)

theorem phase_group (d : ℕ) (θ : ℝ) :
    phased S a d g θ =
      ∑ c : Bool, ∑ q, Mirror.phase (if c then 0 else electron q) θ •
        liftR (facePart S g a d c q) := by
  simp only [phased,Finset.sum_apply,Pi.smul_apply,Fintype.sum_prod_type,facePart,
    liftR_sum,liftR_smul,Finset.smul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm (s:=(univ : Finset Bool))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm (s:=(univ : Finset Bool))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
  simp only [wave,selected,carried,smul_comm (g * channelRate _ _ _)]

theorem complex_fence (d : ℕ) (θ : ℝ) :
    phased S a d g θ = liftR (fence S g a d) + insertion (facePart S g a d false false) θ := by
  rw [phase_group,composite]
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,phase_zero,one_smul,
    electron,liftR_add,insertion,part_tr,sub_smul]
  abel

theorem send_phase (he : Even d) (θ : ℝ) :
    (foldMap a b).pushC (phased S a d g θ) =
      liftR ((foldMap a b).push (fence S g a d)) + insertion (arrival a b g S.ξ S.ζ) θ := by
  simp only [complex_fence,insertion,map_add,map_smul,Signed.real,Signed.push_transpose,
    part_push S g a b he]

end Fold


end Dimer
end Mol
end Plaquette
