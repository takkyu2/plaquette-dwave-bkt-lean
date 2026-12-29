module

public import Plaquette.RushGram
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Thermal Cauchy–Schwarz on the full electronic space, without a dimension factor. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

def eval (H : CM κ) : CM κ →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap κ ℂ ℂ).comp (LinearMap.mulLeft ℂ (exp H))
def massT (H : CM κ) := ‖(exp H).trace‖

theorem eval_eq (H X : CM κ) : eval H X = (exp H * X).trace := rfl
theorem mass_one (H : CM κ) : ‖eval H 1‖ = massT H := by rw [eval_eq,mul_one,massT]

theorem root_op (h : H.IsHermitian) : ∃ S, Sᴴ=S ∧ S*S = exp H := by
  refine ⟨exp ((1/2:ℝ) • H),?_,?_⟩
  · rw [← Matrix.exp_conjTranspose,conjTranspose_smul,star_trivial,h.eq]
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
    show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]

theorem middle (h : H.IsHermitian) (A B X : CM κ) :
    ‖eval H (A*X*B)‖^2 ≤ ‖eval H (A*Aᴴ)‖ * (‖X‖^2 * ‖eval H (Bᴴ*B)‖) := by
  obtain ⟨S,hs,he⟩ := root_op h
  have he' (X : CM κ) : eval H X = (S*X*S).trace := by
    rw [eval_eq,← he,trace_mul_cycle S X S,Matrix.mul_assoc]
  rw [he',he',he',
    show S*(A*X*B)*S = S*A*(X*(B*S)) by simp only [Matrix.mul_assoc],
    show S*(A*Aᴴ)*S = (S*A) * (S*A)ᴴ by rw [conjTranspose_mul,hs];simp [Matrix.mul_assoc],
    show S*(Bᴴ*B)*S = (B*S)ᴴ * (B*S) by rw [conjTranspose_mul,hs];simp [Matrix.mul_assoc],
    trace_mul_comm (S*A) (S*A)ᴴ,hs_norm,hs_norm]
  exact (square_trace ..).trans (mul_le_mul_of_nonneg_left (hs_mul ..) (hs_nn _))

end Charge
end Plaquette
