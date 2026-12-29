module

public import Plaquette.RushPiece
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Exact Ward identity at one orbital with or without insertion of the total-charge rotation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

theorem cyclic (h : exp H * A = B * exp H)
    (he : A * W = z • (W * A)) (X : CM κ) :
    observe H W (X*B) = z * observe H W (A*X) := by
  rw [obs,obs,eval_eq,eval_eq,← Matrix.mul_assoc (exp H) W,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc B,← Matrix.mul_assoc B,← h,Matrix.mul_assoc _ A,he,
    Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  simp only [Matrix.mul_assoc]

theorem single (h : exp H * A = B * exp H)
    (he : A * W = z • (W * A)) (C X : CM κ) (r : ℂ) :
    observe H W (term r A B C * X) =
      r * (1-z) * observe H W (A*C*X) + r * observe H W (C * kick false X B) := by
  rw [term,Matrix.smul_mul,sub_mul,map_smul,map_sub,smul_eq_mul,even_kick,mul_sub C,
    ← Matrix.mul_assoc C X,map_sub,cyclic h he]
  simp only [Matrix.mul_assoc]
  ring

end Charge
end Plaquette
