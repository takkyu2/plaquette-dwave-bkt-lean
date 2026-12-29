module

public import Plaquette.MolCellGap
public import Plaquette.MolCellTicket
public import Plaquette.Bandwidth
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Restrictions of the physical chemical potential and the unperturbed energy to a whole vertex. -/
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

open Beads
open Crown.Twins (Mix Range oven oven_sym)
variable {q : Mix} {r t γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

def volts := numberOp - (7:ℝ) • (1:Op Orb)

theorem volts_cut (l : Levels) :
    volts * Mol.low l = (2:ℝ) • (floorOp l).op axial := by
  change _ = (2:ℝ) • (row l).extend axial
  rw [Units.formula,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  simp only [axial,diagonal_apply,poleBit,Bool.true_eq_false,Bool.false_eq_true,ite_false,
    ite_true,zero_smul,zero_add,add_zero]
  change _ = (2:ℝ) • ((1/2:ℝ) • vecMulVec (bUnit l) (bUnit l) +
    (-(1/2):ℝ) • vecMulVec (sUnit l) (sUnit l))
  rw [volts,sub_mul,Matrix.smul_mul,one_mul,Mol.low,mul_add,mul_vecMulVec,mul_vecMulVec,
    b_charge,s_charge,smul_vecMulVec,smul_vecMulVec]
  module

theorem volts_on (hb : Back M) (l : Levels) (i : Tag J) :
    (M i).atSite volts * (board hb l).full.P =
    (2:ℝ) • (board hb l).full.op (tag i axial) := by
  conv => lhs; rhs; rw [← full_gate hb l i]
  rw [← Matrix.mul_assoc,← map_mul,volts_cut,map_smul,Matrix.smul_mul,Panel.one_tag]
  rfl

omit [DecidableEq J] in
theorem core_sym (M : Tag J → Rep κ) (l : Levels) (U d : ℝ) : (core M l U d).IsSymm := by
  simp only [IsSymm,core,transpose_sum,← Rep.tr,(sym l U d).eq]

theorem core_low (hb : Back M) (hl : Matches l U d) :
    core M l U d * (board hb l).full.P = 0 := by
  rw [core,Finset.sum_mul]
  refine sum_eq_zero fun i _ => ?_
  conv => lhs; rhs; rw [← full_gate hb l i]
  have he : base l U d * Mol.low l = 0 := by
    rw [Mol.low,mul_add,mul_vecMulVec,mul_vecMulVec,hl.s_zero,hl.b_zero]
    simp
  rw [← Matrix.mul_assoc,← map_mul,he,map_zero,zero_mul]

def idle (M : Tag J → Rep κ) (hb : Back M) (l : Levels) (U d β t : ℝ) (q : Mix) (γ : ℝ) :=
  (-β) • core M l U d + (board hb l).full.op (oven J t q γ)

theorem idle_sym (hb : Back M) : (idle M hb l U d β t q γ).IsSymm := by
  apply IsSymm.add ((core_sym ..).smul _)
  rw [IsSymm,← Corner.tr,(oven_sym ..).eq]

theorem idle_low (hb : Back M) (hl : Matches l U d) :
    idle M hb l U d β t q γ * (board hb l).full.P =
      (board hb l).full.op (oven J t q γ) := by
  rw [idle,add_mul,Matrix.smul_mul,core_low hb hl,smul_zero,zero_add,Corner.right]

theorem idle_pay (hb : Back M) (hl : Matches l U d) (hβ : 0 ≤ β)
    (he : ‖oven J t q γ‖ ≤ a) (μ : Sq κ →ₗ[ℝ] ℝ) (hs : Law μ) :
    μ (idle M hb l U d β t q γ + (β*gap) • (1-(board hb l).full.P)) ≤ a := by
  rw [idle,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have ht := (le_abs_self _).trans ((hs.bound _).trans (((board hb l).full.norm _).trans he))
  linarith only [ht,mul_le_mul_of_nonneg_left (core_gap hb hl hs) hβ]

end Cellar
end Mol
end Plaquette
