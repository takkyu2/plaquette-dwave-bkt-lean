module

public import Plaquette.DimerBalance
public import Plaquette.FabricAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The two coefficients of the exchange moment, in the normalization of (C2). -/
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

variable (μ : Sq κ →ₗ[ℝ] ℝ)

def combine (a b : ℝ) (e : Link n d) :=
  a/2 * A.net.diagonalBond μ e + b/2 * A.net.crossBond μ e

theorem same_cost (h : ℝ) (x : Grid n d) :
    A.combine μ h h (.inl x) = A.unit * h *
      ((A.ratio*(1+A.q.j)+A.ratio*(A.q.v+A.q.w)) *
        (Stellar.aVal μ (A.pieces x)-Stellar.zVal μ (A.pieces x))) := by
  simp only [combine,Fabric.diagonalBond,Fabric.crossBond,A.j_in,A.z_in,
    Stellar.aVal,Stellar.zVal,Stellar.inside]
  simp only [net,src,dst,Fabric.face,pieces,Gem.pieces]
  ring

theorem near_cost (h k : ℝ) (a : Fin n) (x : Grid n d) :
    ∑ i, ∑ j, A.combine μ h k (.inr (a,x,i,j)) =
      2*A.q.J*(h*(
        Stellar.bVal μ (A.pieces x) (A.pieces (Crystal.step a x)) false +
        A.q.v*Stellar.qVal μ (A.pieces x) (A.pieces (Crystal.step a x)) false +
        A.q.j*Stellar.bVal μ (A.pieces x) (A.pieces (Crystal.step a x)) true +
        A.q.w*Stellar.qVal μ (A.pieces x) (A.pieces (Crystal.step a x)) true) +
        k*(A.q.v*Stellar.bVal μ (A.pieces x) (A.pieces (Crystal.step a x)) false +
        Stellar.qVal μ (A.pieces x) (A.pieces (Crystal.step a x)) false +
        A.q.w*Stellar.bVal μ (A.pieces x) (A.pieces (Crystal.step a x)) true +
        A.q.j*Stellar.qVal μ (A.pieces x) (A.pieces (Crystal.step a x)) true)) := by
  simp only [Fintype.sum_bool,combine,Fabric.diagonalBond,Fabric.crossBond,A.j_out,A.z_out,
    Stellar.bVal,Stellar.qVal,Stellar.joint,Bool.false_eq_true,Bool.true_eq_false,
    ite_true,ite_false]
  simp only [net,src,dst,Fabric.face,pieces,Gem.pieces]
  ring

variable [NeZero n]
theorem combine_all (h k : ℝ) :
    (∑ x, A.combine μ h h (.inl x)) +
      (∑ a, ∑ x, ∑ i, ∑ j, A.combine μ h k (.inr (a,x,i,j))) =
      A.unit * (h*A.cost0 μ + k*A.cost1 μ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  simp only [A.same_cost,A.near_cost,cost0,cost1,price,Stellar.first,Stellar.second,
    Stellar.Compass.readings,Stellar.Compass.nearby,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,Fintype.card_fin,A.step_eq,unit]
  field_simp
  ring


end ArrayData

end Dimer
end Mol
end Plaquette
