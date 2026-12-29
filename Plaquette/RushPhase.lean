module

public import Plaquette.RushKms
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Every charged smearing transforms with exactly its original electronic phase. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

open MeasureTheory

theorem act_phase (hw : Commute W H) (he : W * X = z • (X * W)) (t : ℝ) :
    W * act H t X = z • (act H t X * W) := by
  have hf (t) : Commute W (run H t) := ((hw.smul_right Complex.I).smul_right (t:ℝ)).exp_right
  rw [act,← Matrix.mul_assoc,← Matrix.mul_assoc,(hf _).eq,Matrix.mul_assoc _ W,he,
    Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ W,
    (hf _).eq]
  simp only [Matrix.mul_assoc]

variable [Nonempty κ]
theorem preserve (h : H.IsHermitian) (hw : Commute W H)
    (he : W * X = z • (X * W)) (a b : ℝ) :
    W * smooth a b H X = z • (smooth a b H X * W) := by
  let L := LinearMap.mulLeft ℂ W
  let R := z • LinearMap.mulRight ℂ W
  change L _ = R _
  rw [smooth_commute h,smooth_commute h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [trail,map_smul]
  exact congrArg (_ • ·) (act_phase hw he _)

end Charge
end Plaquette
