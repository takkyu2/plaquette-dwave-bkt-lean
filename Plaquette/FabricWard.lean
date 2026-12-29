module

public import Plaquette.FabricVirial
public import Plaquette.MolWireCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Ward identities on a molecular graph, with six and eight electrons both in the original particle convention. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Fabric
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Fabric κ I E)

open Crown

def skew : Sq Bool := (1/2:ℝ) • (up - down)
def north (i : I) := (G.face i).op skew
def high (i : I) := (G.face i).op axial
def tally [Fintype I] := ∑ i, Wire.N (G.site i)

theorem y_bracket : lie flat skew = -axial := by
  ext i j
  cases i <;> cases j <;> norm_num [lie,Matrix.mul_apply,Fintype.sum_bool,flat,skew,up,down,
    axial,poleBit,Matrix.single_apply]
theorem z_bracket : lie flat axial = -skew := by
  ext i j
  cases i <;> cases j <;> norm_num [lie,Matrix.mul_apply,Fintype.sum_bool,flat,skew,up,down,
    axial,poleBit,Matrix.single_apply]

theorem link_xy (i j : I) :
    Stellar.lateral (G.face i) (G.face j) =
    (2:ℝ) • (G.east i * G.east j - G.north i * G.north j) := by
  simp only [Stellar.lateral,east,north,flat,skew,map_add,map_sub,map_smul,
    Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,sub_mul,mul_sub]
  module

variable [Fintype I]
theorem tally_one (i : I) (B : Op Orb) :
    lie G.tally ((G.site i).atSite B) = (G.site i).atSite (lie numberOp B) := by
  rw [tally,lie_one i _ (fun j hj => (G.outside hj).left num_even B)]
  exact Wire.lie_map _ _ _

theorem tally_up (i : I) : lie G.tally ((G.face i).op up) =
    (2:ℝ) • (G.face i).op up := by
  rw [face,Wire.up_peg,G.tally_one,Wire.peg_lie,map_smul]
  norm_num [Mol.count]

theorem tally_down (i : I) : lie G.tally ((G.face i).op down) =
    (-2:ℝ) • (G.face i).op down := by
  rw [face,Wire.down_peg,G.tally_one,Wire.peg_lie,map_smul]
  norm_num [Mol.count]

theorem tally_east (i : I) : lie G.tally (G.east i) = (2:ℝ) • G.north i := by
  simp only [east,north,flat,skew,map_smul,map_add,map_sub,lie_smul,lie_add,G.tally_up,G.tally_down]
  module

theorem tally_north (i : I) : lie G.tally (G.north i) = (2:ℝ) • G.east i := by
  simp only [east,north,flat,skew,map_smul,map_add,map_sub,lie_smul,lie_sub,G.tally_up,G.tally_down]
  module

variable {K : Sq κ} (h : Commute K G.tally)
include h

theorem east_product (i j : I) : Gibbs.avg K (G.east i * G.east j) =
    Stellar.xy (Gibbs.avg K) (G.face i) (G.face j)/4 := by
  have he := Lie_U1 h (G.tally_east i) (G.tally_north j)
  rw [Stellar.xy,G.link_xy,map_smul,smul_eq_mul,map_sub]
  linarith only [he]

theorem north_product (i j : I) : Gibbs.avg K (G.north i * G.north j) =
    -(Stellar.xy (Gibbs.avg K) (G.face i) (G.face j)/4) := by
  rw [← G.east_product h,Lie_U1 h (G.tally_east i) (G.tally_north j),neg_neg]


end Fabric
end Mol
end Plaquette
