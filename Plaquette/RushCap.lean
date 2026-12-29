module

public import Plaquette.RushUnit
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two-sided insertion bound on the unnormalized thermal trace. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

theorem Twist.twin (hw : Twist H W) (h : H.IsHermitian) (X : CM κ)
    (ha : ‖eval H (A*Aᴴ)‖ ≤ R) (hb : ‖eval H (B*Bᴴ)‖ ≤ R) :
    ‖observe H W (A*X*Bᴴ)‖ ≤ R*‖X‖ := by
  have hr := (norm_nonneg _).trans ha
  have hh := middle h (W*A) Bᴴ X
  rw [hw.turn,conjTranspose_conjTranspose] at hh
  rw [obs,← Matrix.mul_assoc,← Matrix.mul_assoc]
  apply le_of_sq_le_sq _ (by positivity)
  refine hh.trans ((mul_le_mul ha (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
    (by positivity) hr).trans_eq ?_)
  ring

theorem Twist.cap (hw : Twist H W) (h : H.IsHermitian) (X : CM κ) :
    ‖observe H W X‖ ≤ massT H * ‖X‖ := by
  have he : ‖eval H ((1:CM κ) * (1:CM κ)ᴴ)‖ ≤ massT H := by
    rw [conjTranspose_one,mul_one,mass_one]
  simpa only [one_mul,conjTranspose_one,mul_one] using hw.twin h X he he

end Charge
end Plaquette
