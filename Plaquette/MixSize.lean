module

public import Plaquette.Placed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Averaging bounds in a real history space with weights of either sign. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]

variable {J Y : Type} [Fintype J]


variable {z : ℝ}

theorem size_cross (hz : 0 ≤ z) {x y : I → ℝ} (hx : size x ≤ z) (hy : size y ≤ z) :
    |x ⬝ᵥ y| ≤ z := by
  have h₁ : Small x 1 z := by simpa only [Small,one_pow,one_mul] using hx
  have h₂ : Small y 1 z := by simpa only [Small,one_pow,one_mul] using hy
  simpa using (h₁.pair h₂ zero_le_one zero_le_one hz)

theorem combine_size (hz : 0 ≤ z) {X : J → I → ℝ} (hx : ∀ i, size (X i) ≤ z)
    (v : J → ℝ) :
    size (combine v X) ≤ (∑ i, |v i|)^2*z := by
  rw [size,combine,sum_dotProduct,sq,Finset.sum_mul,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [dotProduct_sum,Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (size_cross hz (hx i) (hx j)) (by positivity)

theorem together_size (hz : 0 ≤ z) {X : J → J → I → ℝ}
    (hx : ∀ i j, size (X i j) ≤ z)
    {u v : J → ℝ} (hu : ∑ i, |u i| ≤ 1.36) (hv : ∑ j, |v j| ≤ 1.36) :
    size (together u v X) ≤ 1.36^4*z := by
  have he (i) := combine_size hz (hx i) v
  refine (combine_size (by positivity) he u).trans ?_
  have hm := pow_le_pow_left₀ (show 0 ≤ ∑ i, |u i| by positivity) hu 2
  have hn := pow_le_pow_left₀ (show 0 ≤ ∑ j, |v j| by positivity) hv 2
  rw [← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hm hn (sq_nonneg _) (by norm_num)) hz]

end Phase

end Surface
end Plaquette
