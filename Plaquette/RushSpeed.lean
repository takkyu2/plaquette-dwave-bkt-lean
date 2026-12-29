module

public import Plaquette.RushMove
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Uniform norm and derivative of the Heisenberg dynamics. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Nonempty κ]

theorem run_norm (h : H.IsHermitian) (t : ℝ) : ‖run H t‖ = 1 :=
  CStarRing.norm_of_mem_unitary (run_unitary h t)

theorem act_bound (h : H.IsHermitian) (t : ℝ) (X : CM κ) : ‖act H t X‖ ≤ ‖X‖ := by
  have he := norm_mul_le (run H t * X) (run H (-t))
  rw [run_norm h,mul_one] at he
  exact he.trans ((norm_mul_le _ _).trans_eq (by rw [run_norm h,one_mul]))

theorem act_norm (h : H.IsHermitian) (t : ℝ) (X : CM κ) : ‖act H t X‖ = ‖X‖ :=
  le_antisymm (act_bound h ..) (by simpa using act_bound h (-t) (act H t X))

omit [Nonempty κ] in
theorem speed (H X : CM κ) (t : ℝ) :
    HasDerivAt (fun u => act H u X) (Complex.I • act H t (bracket H X)) t := by
  let S := Complex.I • H
  have hl := (hasDerivAt_exp_smul_const S t).mul_const X
  have hr := (hasDerivAt_exp_smul_const' S (-t)).scomp t (hasDerivAt_id' t).neg
  convert hl.mul hr using 1
  · rfl
  rw [show Complex.I • act H t (bracket H X) = act H t (bracket S X) by
    simp only [act,bracket,S,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]]
  simp only [act,run,bracket,Function.comp_apply,neg_smul,one_smul,mul_neg,
    mul_sub,sub_mul,Matrix.mul_assoc,S]
  abel

theorem close (h : H.IsHermitian) (t : ℝ) (X : CM κ) :
    ‖act H t X - X‖ ≤ ‖bracket H X‖ * |t| := by
  have hu := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (speed H X t).hasDerivWithinAt) (fun t _ => by
      rw [norm_smul,Complex.norm_I,one_mul,act_norm h]) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ 0) (Set.mem_univ t) (C:=‖bracket H X‖)
  simpa [Real.norm_eq_abs] using hu

end Charge
end Plaquette
