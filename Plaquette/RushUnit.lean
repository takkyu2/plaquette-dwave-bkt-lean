module

public import Plaquette.RushState
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Moving a unitary charge phase across the positive Gibbs weight. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

def Twist (H W : CM κ) := Commute W H ∧ Wᴴ*W = 1 ∧ W*Wᴴ = 1
def observe (H W : CM κ) := (eval H).comp (LinearMap.mulLeft ℂ W)

theorem obs (H W X : CM κ) : observe H W X = eval H (W*X) := rfl
@[simp] theorem unity (H X : CM κ) : observe H 1 X = eval H X := by rw [obs,one_mul]
theorem unit (H : CM κ) : Twist H 1 := by simp [Twist,Commute.one_left]

theorem adj_eval (h : H.IsHermitian) (X : CM κ) : eval H Xᴴ = star (eval H X) := by
  rw [eval_eq,eval_eq,← trace_conjTranspose,conjTranspose_mul,← Matrix.exp_conjTranspose,h.eq,
    trace_mul_comm]

theorem Twist.slide (hw : Twist H W) (X : CM κ) : eval H (W*X) = eval H (X*W) := by
  rw [eval_eq,eval_eq,← Matrix.mul_assoc,← hw.1.exp_right.eq,Matrix.mul_assoc,
    trace_mul_comm W,Matrix.mul_assoc]

theorem Twist.adjoint (hw : Twist H W) (h : H.IsHermitian) : Twist H Wᴴ := by
  have he := congrArg Matrix.conjTranspose hw.1.eq
  rw [conjTranspose_mul,conjTranspose_mul,h.eq] at he
  rw [Twist,conjTranspose_conjTranspose]
  exact ⟨he.symm,hw.2.2,hw.2.1⟩

theorem Twist.reflect (hw : Twist H W) (h : H.IsHermitian) (X : CM κ) :
    observe H Wᴴ Xᴴ = star (observe H W X) := by
  rw [obs,obs,(hw.adjoint h).slide,← conjTranspose_mul,adj_eval h]

theorem Twist.turn (hw : Twist H W) (X : CM κ) :
    eval H (W*X*(W*X)ᴴ) = eval H (X*Xᴴ) := by
  rw [conjTranspose_mul,Matrix.mul_assoc,hw.slide,Matrix.mul_assoc,
    Matrix.mul_assoc,hw.2.1,mul_one]

end Charge
end Plaquette
