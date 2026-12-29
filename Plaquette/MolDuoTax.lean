module

public import Plaquette.MolDuoForm
public import Plaquette.MolCellRange
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Combine the exact exchange with the chemical change and scalar shift of a single inner bond. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

namespace Duo
variable {L R D F : Rep κ} {v w : Labels} {g β b γ : ℝ}

theorem panel_pair (hb : Back M) (l : Levels) (i j : Tag J) (A B : Sq Bool) :
    piece (M i) (M j) l A B * (board hb l).full.P =
      (board hb l).full.op (tag i A * tag j B) := by
  rw [piece,Matrix.mul_assoc,Corner.mul,(board hb l).one_tag i,Matrix.mul_assoc,Corner.left,
    (board hb l).one_tag j]
  rfl

theorem tax_cut (hb : Back M) (l : Levels) (i j : Tag J) (U d γ : ℝ) :
    let E := (board hb l).full
    tax J (M i) (M j) l U d γ * E.P = E.op
      ((-slope J (rates l).J (rates l) γ) • (tag i axial + tag j axial) +
      (-(offset l (between (M i) (M j)) + shiftCost J (rates l).J (rates l) γ)) • (1:Double J)) := by
  dsimp only
  rw [tax,add_mul,Matrix.smul_mul,Matrix.smul_mul,add_mul,volts_on hb,volts_on hb,one_mul,
    map_add,map_smul,map_add,map_smul]
  unfold Corner.P
  module

theorem spin_tr (i : Tag J) (A : Sq Bool) : (tag i A)ᵀ = tag i Aᵀ := by
  rw [tag,wing_tr,atLeaf_tr];rfl

theorem single_spin (i : Tag J) : tag i 1 = 1 := by rw [tag,map_one,map_one]

theorem inner_cut (hb : Back M) (l : Levels) (i j : Tag J) (U d γ : ℝ) :
    let E := (board hb l).full
    (tax J (M i) (M j) l U d γ + link (M i) (M j) l U d) * E.P =
      -E.op (turn i j (rates l).J (rates l) γ) := by
  dsimp only
  rw [add_mul,tax_cut hb,link_eq]
  simp only [add_mul,sub_mul,Matrix.smul_mul,panel_pair,turn,bare,single_spin,one_mul,
    between,hb.side]
  rw [← map_neg]
  simp only [← map_smul,← map_add,← map_sub]
  apply congrArg
  unfold factorX factorZ Jw Zw Seven.Prism.Couplings.Jw Seven.Prism.Couplings.Zw
  module

end Duo

end Cellar
end Mol
end Plaquette
