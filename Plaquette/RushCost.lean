module

public import Plaquette.RushSpeed
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Use both parities, with odd for the anticommutator and even for the commutator. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

def kick (s : Bool) (A X : CM κ) := if s then A*X+X*A else A*X-X*A
def variation [Fintype J] (E : J → CM κ) (s : Bool) (X : CM κ) := ∑ i, ‖kick s (E i) X‖

omit [DecidableEq κ] in
@[simp] theorem odd_kick (A X : CM κ) : kick true A X = A*X+X*A := rfl
omit [DecidableEq κ] in
@[simp] theorem even_kick (A X : CM κ) : kick false A X = A*X-X*A := rfl

theorem kick_flip (s : Bool) (A X : CM κ) : ‖kick s A X‖ = ‖kick s X A‖ := by
  cases s
  · exact norm_sub_rev ..
  rw [odd_kick,odd_kick,add_comm]

omit [DecidableEq κ] in
theorem kick_scale (s : Bool) (z : ℂ) (A X : CM κ) :
    kick s (z • A) X = z • kick s A X := by
  cases s <;> simp [smul_add,smul_sub]

theorem kick_time (s : Bool) (H X Y : CM κ) (t : ℝ) :
    act H t (kick s X Y) = kick s (act H t X) (act H t Y) := by
  cases s
  · rw [even_kick,act_sub,act_mul,act_mul,even_kick]
  have ha (X Y : CM κ) : act H t (X+Y) = act H t X + act H t Y := by
    simp only [act,mul_add,add_mul]
  rw [odd_kick,ha,act_mul,act_mul,odd_kick]

theorem kick_speed (s : Bool) (H X Y : CM κ) (t : ℝ) :
    HasDerivAt (fun u => kick s (act H u X) Y)
      (Complex.I • kick s (act H t (bracket H X)) Y) t := by
  have hl := (speed H X t).mul_const Y
  have hr := (speed H X t).const_mul Y
  cases s
  · simpa only [even_kick,Matrix.smul_mul,Matrix.mul_smul,smul_sub] using hl.fun_sub hr
  simpa only [odd_kick,Matrix.smul_mul,Matrix.mul_smul,smul_add] using hl.fun_add hr

end Charge
end Plaquette
