module

public import Plaquette.Colors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A complex symmetric interpolation is controlled by the ordinary Gibbs trace of its entrywise real part. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor NormedSpace Net
open scoped Matrix.Norms.Operator
variable {κ : Type} {n : ℕ}

def real (X : CM κ) : Sq κ := X.map Complex.re

theorem real_add (X Y : CM κ) : real (X+Y) = real X + real Y := by ext; simp [real]
theorem real_lift (X : Sq κ) : real (liftR X) = X := by ext; simp [real]
theorem real_sum {α : Type} (s : Finset α) (X : α → CM κ) :
    real (∑ a ∈ s, X a) = ∑ a ∈ s, real (X a) := by
  ext; simp [real, Matrix.sum_apply]

theorem real_symmetric {X : CM κ} (h : Xᵀ = X) : (real X).IsSymm := congrArg real h

theorem split {X : CM κ} (h : Xᵀ = X) : symmPart (dbl X) = dbl (liftR (real X)) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  have he : X j i = X i j := congrFun (congrFun h i) j
  cases b <;> cases c <;> simp [real,dbl,symmPart,he] <;> ring

variable [Fintype κ] [DecidableEq κ]
theorem majorize [Nonempty κ] (β : ℝ) {X : CM κ} (h : Xᵀ = X) :
    ‖(exp ((-β) • X)).trace‖ ≤ 2 * (exp ((-β) • real X)).trace := by
  refine (Flux.norm_trace _).trans_eq ?_
  have he : real ((-β) • X) = (-β) • real X := by ext; simp [real]
  rw [split (X := (-β) • X) (by rw [transpose_smul,h]),he,← dbl_exp,dbl_trace,
    ← liftR_exp,liftR_trace,Complex.ofReal_re]

theorem matrix_holo {X : LinkField n → CM κ} (h : ∀ i j, Differentiable ℂ (fun w => X w i j)) :
    Differentiable ℂ X := by
  have he : X = (fun w => ∑ i, ∑ j, (Matrix.singleLinearMap (α:=ℂ) ℂ i j).toContinuousLinearMap (X w i j)) :=
    funext fun w => Matrix.matrix_eq_sum_single (X w)
  rw [he]
  exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    (Matrix.singleLinearMap (α:=ℂ) ℂ i j).toContinuousLinearMap.differentiable.comp (h i j)

theorem Board.holo (C : Board κ n) (s A : Finset (Bond n)) (β : ℝ) :
    Differentiable ℂ (C.varied s A β) := by
  have hd : Differentiable ℂ (C.dressed s A) :=
    (differentiable_const _).add (Differentiable.fun_sum fun f _ =>
      matrix_holo (X:= C.tint s A f) fun i j => (holo_poly C.p f i j A).mul_const _)
  have he : Differentiable ℂ (exp : CM κ → CM κ) := fun M =>
    (exp_analytic (𝕂 := ℂ) M).differentiableAt
  exact (traceLinearMap κ ℂ ℂ).toContinuousLinearMap.differentiable.comp
    (he.comp (hd.const_smul (-β)))

end Odd
end Plaquette
