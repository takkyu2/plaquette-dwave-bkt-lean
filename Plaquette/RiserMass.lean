module

public import Plaquette.RushNumber
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Thermal Cauchy–Schwarz in a prescribed sector, including empty adjacent sectors. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

namespace Ladder
variable {P Q U : CM κ} [Fintype ι] {E : ι × Bool → CM κ}

structure Gate (H P : CM κ) : Prop where
  still : Commute P H
  herm : Pᴴ = P
  sq : P*P = P

def mass (H P : CM κ) := ‖eval H P‖

theorem Gate.slide (h : Gate H P) (X : CM κ) : eval H (P*X) = eval H (X*P) := by
  rw [eval_eq,eval_eq,← Matrix.mul_assoc,← h.still.exp_right.eq,Matrix.mul_assoc,
    trace_mul_comm P,Matrix.mul_assoc]

theorem Gate.pad (h : Gate H P) (X : CM κ) : eval H (P*X*P) = observe H P X := by
  rw [← h.slide,← Matrix.mul_assoc,h.sq,obs]

theorem Gate.cs [Nonempty κ] (h : Gate H P) (hh : H.IsHermitian) (X : CM κ) :
    ‖observe H P X‖^2 ≤ mass H P * ‖observe H P (Xᴴ*X)‖ := by
  have he := middle hh P (X*P) 1
  rw [mul_one,← Matrix.mul_assoc,h.pad,h.herm,h.sq,norm_one,one_pow,one_mul,
    conjTranspose_mul,h.herm,Matrix.mul_assoc P Xᴴ,← Matrix.mul_assoc Xᴴ,
    ← Matrix.mul_assoc,h.pad] at he
  exact he

theorem Gate.cap (h : Gate H P) (hh : H.IsHermitian) (X : CM κ) :
    ‖observe H P X‖ ≤ mass H P * ‖X‖ := by
  have he := middle hh P P X
  rw [h.pad,h.herm,h.sq] at he
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine he.trans_eq ?_
  ring

theorem Gate.smooth (h : Gate H P) (h' : Gate H Q) (hh : H.IsHermitian)
    [Nonempty κ] (hc : X*P = Q*X) (a b : ℝ) :
    Charge.smooth a b H X * P = Q * Charge.smooth a b H X := by
  let L := LinearMap.mulRight ℂ P
  let R := LinearMap.mulLeft ℂ Q
  change L _ = R _
  rw [smooth_commute hh,smooth_commute hh]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [trail,map_smul]
  refine congrArg (_ • ·) ?_
  have hf {W : CM κ} (hw : Gate H W) (t) : Commute W (run H t) :=
    ((hw.still.smul_right Complex.I).smul_right (t:ℝ)).exp_right
  change act H _ X * P = Q * act H _ X
  rw [act,Matrix.mul_assoc,← (hf h _).eq,← Matrix.mul_assoc,Matrix.mul_assoc _ X,
    hc,← Matrix.mul_assoc,← (hf h' _).eq]
  simp only [Matrix.mul_assoc]

end Ladder
end Charge
end Plaquette
