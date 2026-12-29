module

public import Plaquette.FabricSpin
public import Plaquette.DimerFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Convert the sign of each interlayer factor in the physical 6-to-8 convention. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)

def shift := A.ratio * ((A.q.v + A.q.w)/4 - (1+A.q.j)/2)

theorem dir_in (x : Grid n d) : A.net.dir (.inl x) = true := A.same x
theorem dir_out (a : Fin n) (x : Grid n d) (i j : Bool) :
    A.net.dir (.inr (a,x,i,j)) = (!(xor i j)) := A.opposite a x i j
theorem j_in (x : Grid n d) : A.net.j (.inl x) = A.unit * A.ratio * (1 + A.q.j) := by
  rw [Fabric.j,A.coefficient_in,A.dir_in]
  change 2*(n:ℝ)*A.ratio * (A.q.J * (1+A.q.j)) = _
  unfold unit
  ring
theorem z_in (x : Grid n d) : A.net.z (.inl x) = A.unit * A.ratio * (A.q.v + A.q.w) := by
  rw [Fabric.z,A.coefficient_in,A.dir_in]
  change 2*(n:ℝ)*A.ratio * (A.q.J * (A.q.v+A.q.w)) = _
  unfold unit
  ring
theorem j_out (a : Fin n) (x : Grid n d) (i j : Bool) :
    A.net.j (.inr (a,x,i,j)) = A.q.J * (if i = j then 1 + A.q.j else 1 - A.q.j) := by
  rw [Fabric.j,A.coefficient_out,A.dir_out,one_mul]
  cases i <;> cases j <;> rfl
theorem z_out (a : Fin n) (x : Grid n d) (i j : Bool) :
    A.net.z (.inr (a,x,i,j)) = A.q.J * (if i = j then A.q.v + A.q.w else A.q.v - A.q.w) := by
  rw [Fabric.z,A.coefficient_out,A.dir_out,one_mul]
  cases i <;> cases j <;> rfl

variable (μ : Sq κ →ₗ[ℝ] ℝ)

theorem home (x : Grid n d) :
    A.net.spinBond μ (.inl x) =
      A.unit * (4*(A.ratio*(1+A.q.j)*Stellar.aVal μ (A.pieces x) -
        A.ratio*(A.q.v+A.q.w)*Stellar.zVal μ (A.pieces x)/2) + A.shift) := by
  rw [Fabric.spinBond,A.j_in,A.z_in]
  simp only [Stellar.aVal,Stellar.zVal,Stellar.inside,shift]
  change A.unit * A.ratio * (1+A.q.j)/2 * Stellar.xy μ (A.pieces x false) (A.pieces x true)
    - A.unit * A.ratio * (A.q.v+A.q.w) * Stellar.zz μ (A.pieces x false) (A.pieces x true) = _
  ring

theorem outer (a : Fin n) (x : Grid n d) :
    ∑ i, ∑ j, A.net.spinBond μ (.inr (a,x,i,j)) =
      8*A.q.J*(
        Stellar.bVal μ (A.pieces x) (A.pieces (Crystal.step a x)) false +
        A.q.v*Stellar.qVal μ (A.pieces x) (A.pieces (Crystal.step a x)) false/2 +
        A.q.j*Stellar.bVal μ (A.pieces x) (A.pieces (Crystal.step a x)) true +
        A.q.w*Stellar.qVal μ (A.pieces x) (A.pieces (Crystal.step a x)) true/2) := by
  have eq (i j : Bool) : A.net.spinBond μ (.inr (a,x,i,j)) =
      A.q.J * (if i = j then 1 + A.q.j else 1 - A.q.j) / 2 *
      Stellar.xy μ (A.pieces x i) (A.pieces (Crystal.step a x) j) -
      A.q.J * (if i = j then A.q.v + A.q.w else A.q.v - A.q.w) *
      Stellar.zz μ (A.pieces x i) (A.pieces (Crystal.step a x) j) := by
    rw [Fabric.spinBond,A.j_out,A.z_out]
    rfl
  simp only [Fintype.sum_bool,eq,Stellar.bVal,Stellar.qVal,Stellar.joint,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false]
  ring

end ArrayData

end Dimer
end Mol
end Plaquette
