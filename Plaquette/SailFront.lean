module

public import Plaquette.SailChannel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Identify the two directed near-face blocks, including the staggered hopping sign. -/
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

theorem moving_forward (a : Fin n) (x : Grid n d) (g ξ ζ : ℝ) :
    (g*direction a x) • moving (stage (Crystal.step a x)) (stage x) ξ ζ = forward a x g ξ ζ := by
  simp only [moving,signal_eq,stage,forward,fare,Dimer.port,raw]

theorem turn_link (a : Fin n) (t : Face a d) (k : Port) (s : Bool) :
    panelLink a (t,k,s,true) = (panelLink a (t,k,s,false))ᵀ := by
  simp only [panelLink,merge,transpose_add,transpose_smul,signal,transpose_sum,
    modeOp,ite_true,Bool.false_eq_true,ite_false]

variable (S : Solid n) (g : ℝ) (a : Fin n) (b : Cycle d)

def facePart (a : Fin n) (d : ℕ) (c q : Bool) :=
  ∑ t : Crystal.Slice a d, ∑ k, ∑ s,
    (g*channelRate S k s) •
      (panelLink a ((c,t),k,s,q) ⊗ₖ panelLink a ((c,t),k,s,q))

theorem part_tr (d : ℕ) (c : Bool) :
    facePart S g a d c true = (facePart S g a d c false)ᵀ := by
  simp only [facePart,transpose_sum,transpose_smul,← kroneckerMap_transpose,turn_link]

theorem part_push (he : Even d) :
    (foldMap a b).push (facePart S g a d false false) = arrival a b g S.ξ S.ζ := by
  rw [arrival_eq,facePart,map_sum]
  refine sum_congr rfl fun t _ => ?_
  let x := Surface.rim d (false,t)
  have hh := push_single (plan a b) (colors a d) _ (common a x) S.ξ S.ζ
  rw [docking_desk,docking_desk] at hh
  have ht : tint a x = Crystal.s a t := bank_tint a he _
  have hl : cells a b false x = Crystal.step a (cell a (Crystal.back b 0) t) := by
    rw [Crystal.along,behind]
    simp [x,cells,Surface.rim,bank,in_front]
  have hr : cells a b true x = cell a (Crystal.back b 0) t := rfl
  rw [ht,hl,hr] at hh
  rw [← moving_forward,normal,← smul_smul,← hh,← map_smul]
  simp only [foldMap,Finset.smul_sum,panelLink,channelRate,singleChannel,x,smul_smul]

theorem composite (d : ℕ) :
    fence S g a d = ∑ c, ∑ q, facePart S g a d c q := by
  simp only [fence,Fintype.sum_prod_type,facePart]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm (s:=(univ : Finset Bool))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm (s:=(univ : Finset Bool))]
  exact sum_congr rfl fun _ _ => sum_comm

end Fold


end Dimer
end Mol
end Plaquette
