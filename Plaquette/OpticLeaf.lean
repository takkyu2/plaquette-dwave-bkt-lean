module

public import Plaquette.OpticPrice
public import Plaquette.MolCellSource
public import Plaquette.MolDuoSeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Compression of the two ordered odd legs on one molecule. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Seven.Prism (F entry same_entry forward_entry other_eq ε formW leg ladder)
open Plaquette.Cellar (Units)
open Mol.Cellar (floorOp row)
variable (l : Levels) (t : ℝ)

def line (j b : Bool) := F (!j) (!b) * wait l t * F j b

theorem line_value (j b a c : Bool) :
    Mol.state l a ⬝ᵥ (line l t j b *ᵥ Mol.state l c) =
      2 * entry (sUnit l) (bUnit l) (wait l t) a false (!j) (!b) c true j b := by
  rw [line,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    entry,formW,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem line_low (j b : Bool) :
    Mol.low l * line l t j b * Mol.low l =
      (2 * ε b * channel l t j) • (floorOp l).op Crown.up := by
  have hs : sUnit l ⬝ᵥ (line l t j b *ᵥ sUnit l) = 0 := by
    erw [line_value l t j b false false,
      same_entry l.data.u (wait_function l t)]
    simp
  have hb : bUnit l ⬝ᵥ (line l t j b *ᵥ bUnit l) = 0 := by
    erw [line_value l t j b true true,
      same_entry l.data.u (wait_function l t)]
    simp
  have ht : sUnit l ⬝ᵥ (line l t j b *ᵥ bUnit l) = 0 := by
    erw [line_value l t j b false true,
      forward_entry l.data.u (wait_function l t)]
    simp
  have hx : bUnit l ⬝ᵥ (line l t j b *ᵥ sUnit l) = 2 * ε b * channel l t j := by
    erw [line_value l t j b true false,other_eq l.data.u (wait_function l t),← mul_assoc]
    rfl
  change _ = _ • (row l).extend Crown.up
  rw [Crown.up,Crown.down,transpose_single,Units.single,one_smul]
  rw [Matrix.mul_assoc,Mol.low,mul_add,mul_vecMulVec,mul_vecMulVec]
  simp only [add_mul,mul_add,vecMulVec_mul_vecMulVec,hs,hb,ht,hx,vecMulVec_smul,
    zero_smul,vecMulVec_zero,add_zero,zero_add]
  rfl

end Optic
end Mol
end Plaquette
