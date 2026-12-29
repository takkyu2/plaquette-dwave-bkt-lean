module

public import Plaquette.GroveChain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cauchy–Schwarz bound for the reflected complex pairing. -/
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

abbrev euclid (x : κ → ℂ) := (EuclideanSpace.equiv κ ℂ).symm x

omit [DecidableEq κ] in
theorem euclid_norm (x : κ → ℂ) : ‖x ⬝ᵥ star x‖ = ‖euclid x‖^2 := by
  have he : x ⬝ᵥ star x = ((‖euclid x‖^2:ℝ):ℂ) := by
    rw [EuclideanSpace.norm_sq_eq,dotProduct,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    change x i * star (x i) = ((‖x i‖^2:ℝ):ℂ)
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem bilinear (B : CM κ) (x y : κ → ℂ) :
    ‖(B *ᵥ x) ⬝ᵥ star y‖ ^ 2 ≤ ‖B‖^2 * ‖x ⬝ᵥ star x‖ * ‖y ⬝ᵥ star y‖ := by
  have hh := norm_inner_le_norm (𝕜:=ℂ) (euclid y) (euclid (B *ᵥ x))
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_left
    (l2_opNorm_mulVec B (euclid x)) (norm_nonneg _))
  rw [euclid_norm,euclid_norm,← mul_pow,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

end Grove
end Surface
end Plaquette
