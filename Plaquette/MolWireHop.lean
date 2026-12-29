module

public import Plaquette.MolWireCharge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The forward direction increases the charge at the tip. The tilted sum is an identity on full Fock space. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo

def forward (D F : Rep κ) := ∑ i, shaft D F i true false

theorem fwd_tr (h : Apart D F) : (forward D F)ᵀ = - ∑ i, shaft D F i false true := by
  rw [forward,transpose_sum,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => shaft_tr h i _ _

theorem oriented (h : Apart D F) : hop2 D F = forward D F + (forward D F)ᵀ := by
  rw [hop2,beam,sum_sub_distrib,fwd_tr h,sub_eq_add_neg]
  rfl

theorem fwd_far (h : Apart D F) (z : ℂ) (i : Channel) (t u : Bool) :
    tilt F z (shaft D F i t u) = Complex.exp (z*polarity u) • tint κ (shaft D F i t u) := by
  rw [shaft,map_smul,map_smul,map_mul,map_mul,tilt_far h,tilt_field,Matrix.mul_smul,smul_comm]

theorem fwd_bias (h : Apart D F) (z : ℂ) :
    tilt F z (forward D F) = Complex.exp z • tint κ (forward D F) := by
  simp only [forward,map_sum,fwd_far h,polarity,Bool.false_eq_true,ite_false,
    Complex.ofReal_one,mul_one,smul_sum]

theorem back_bias (h : Apart D F) (z : ℂ) :
    tilt F z (forward D F)ᵀ = Complex.exp (-z) • tint κ (forward D F)ᵀ := by
  simp only [fwd_tr h,map_neg,map_sum,fwd_far h,polarity,ite_true,Complex.ofReal_neg,
    Complex.ofReal_one,mul_neg,mul_one,smul_sum,smul_neg]

theorem tilt_hop (h : Apart D F) (z : ℂ) :
    tilt F z (hop2 D F) =
      Complex.exp z • tint κ (forward D F) + Complex.exp (-z) • tint κ (forward D F)ᵀ := by
  rw [oriented h,map_add,fwd_bias h,back_bias h]

theorem tilt_pair (h : Apart D F) (z : ℂ) :
    tilt F z (sum2 D F l U d) = tint κ (sum2 D F l U d) := by
  rw [sum2,map_add,map_add,tilt_far h,tilt_base]

theorem tilt_bed (h : Apart D F) (z : ℂ) :
    tilt F z (bed2 D F l) = tint κ (bed2 D F l) := by
  rw [bed2,map_mul,map_mul,tilt_far h,tilt_low]

theorem tilt_place (h : Apart D F) (z : ℂ) (l : Levels) (A : Sq Bool) :
    tilt F z ((place D l).op A) = tint κ ((place D l).op A) :=
  tilt_far h _ _

def wirePrice := Real.exp (2*‖numberOp‖) * Real.exp (2*‖numberOp‖)

theorem wirePrice_pos : 0 < wirePrice := by unfold wirePrice;positivity

theorem tilted_norm [Nonempty κ] (F : Rep κ) (hz : |z.re| ≤ 2) (hx : ‖X‖ ≤ a) :
    ‖tilt F z X‖ ≤ wirePrice*a := by
  refine (charged_cost (F.sym number_sym) hz (N_bound F) _).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hx wirePrice_pos.le

end Wire

end Cellar
end Mol
end Plaquette
