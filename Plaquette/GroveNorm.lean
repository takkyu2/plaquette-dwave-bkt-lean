module

public import Plaquette.GrovePair
public import Plaquette.Twist
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The complex boundary pair has norm bounded by the squared norm of one time mode. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

variable {d : ℝ}

theorem creation_size (X : CM κ) (hd : 0 ≤ d) (hx : X*X = 0)
    (ha : X * Xᴴ + Xᴴ * X = d • (1:CM κ)) : ‖X‖^2 ≤ d := by
  have hv : Xᴴ * X = d • (1:CM κ)-X*Xᴴ := by rw [← ha]; simp
  have ht : X*Xᴴ*(X*Xᴴ) = d • (X*Xᴴ) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc X Xᴴ X,hv,mul_sub,Matrix.mul_smul,mul_one,
      ← Matrix.mul_assoc,hx,zero_mul,sub_zero,Matrix.smul_mul]
  have hh := CStarRing.norm_star_mul_self (x:=X*Xᴴ)
  change ‖(X*Xᴴ)ᴴ * (X*Xᴴ)‖ = _ at hh
  rw [conjTranspose_mul,conjTranspose_conjTranspose,ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd] at hh
  have hl : ‖X*Xᴴ‖ ≤ d := by nlinarith
  rw [show X*Xᴴ = star (Xᴴ) * Xᴴ by rw [show star Xᴴ = X from conjTranspose_conjTranspose _],
    CStarRing.norm_star_mul_self,Matrix.l2_opNorm_conjTranspose] at hl
  simpa only [sq] using hl

theorem signal_size (l : List α) (n : ℕ) (f : Signal C α) (hd : 0 ≤ d)
    (ha : anti (linear l n f) (linear l n f)ᵀ = d • 1) :
    ‖liftR (linear l n f)‖^2 ≤ d := by
  let X := linear l n f
  have hh : X*X+X*X = 0 := remove_same ..
  have hx : X*X = 0 := by
    ext i j
    have ht := congrFun (congrFun hh i) j
    rw [Matrix.add_apply,Matrix.zero_apply] at ht
    exact add_self_eq_zero.mp ht
  refine creation_size _ hd ?_ ?_
  · rw [← liftR_mul,show linear l n f * linear l n f = 0 from hx]
    ext; simp
  unfold anti at ha
  rw [liftR_star,← liftR_mul,← liftR_mul,← liftR_add,ha,Mirror.liftR_smul]
  congr 1
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply,h]

end Grove
end Surface
end Plaquette
