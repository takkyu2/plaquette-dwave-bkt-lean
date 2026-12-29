module

public import Plaquette.CellCorner
public import Plaquette.HeatGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact functional calculus inside an invariant low subspace. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Corner

variable (E : Corner ι κ) {A : Sq ι} {X : Sq κ}

theorem transport (h : X*E.P = E.op A) :
    exp X * E.P = E.op (exp A) := by
  have he (n : ℕ) : X^n * E.P = E.op (A^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul];rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',Matrix.mul_assoc,ih,E.mul,← h,Matrix.mul_assoc,E.left]
  have h₁ := (expSeries_hasSum_exp (𝕂:=ℝ) X).mul_right E.P
  have h₂ := (expSeries_hasSum_exp (𝕂:=ℝ) A).mapL E.op.toContinuousLinearMap
  apply HasSum.unique h₁
  refine h₂.congr_fun fun n => ?_
  simp only [expSeries_apply_eq,map_smul,Matrix.smul_mul,he]
  rfl

theorem wait (h : X*E.P = E.op A) (s : ℝ) :
    waitFor X s * E.P = E.op (waitFor A s) := by
  exact E.transport (by rw [Matrix.smul_mul,h,map_smul])

theorem commute (h : X*E.P = E.op A) (hx : X.IsSymm) : Commute X E.P := by
  have he := congrArg Matrix.transpose (show E.P * X * E.P = X*E.P by
    rw [Matrix.mul_assoc,h,E.left])
  rw [transpose_mul,transpose_mul,transpose_mul,hx.eq,E.proj.symm.eq,← Matrix.mul_assoc] at he
  rw [Commute,SemiconjBy,← he,Matrix.mul_assoc,h,E.left]

theorem inside (h : X*E.P = E.op A) (B : Sq ι) :
    X*E.op B = E.op (A*B) := by rw [E.mul,← h,Matrix.mul_assoc,E.left]

theorem small (A : Sq ι) : exp (E.op A) * E.P = E.op (exp A) :=
  E.transport (E.right _)

theorem along (A : Sq ι) : exp (E.op A) = E.op (exp A) + (1-E.P) := by
  have he : exp (E.op A) * (1-E.P) = 1-E.P := by
    have ht := Time.heat_kills
      (H:=E.op A) (X:=1-E.P) (by rw [mul_sub,mul_one,E.right,sub_self]) (-1)
    simpa only [Time.heat,neg_neg,one_smul] using ht
  rw [← E.small,← he,← mul_add,add_sub_cancel,mul_one]

end Corner

end Cellar
end Plaquette
