module

public import Plaquette.RoseSine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Schwarz on the cosine defect and sine together, with the full angular factor. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Filter Topology
open Phase (sn cs size)
variable {I : Type} [Fintype I] {j : I → ℝ} {A B X Y : Sq I}

theorem prism (x y u v : I → ℝ) :
    (x ⬝ᵥ u + y ⬝ᵥ v)^2 ≤ (size x + size y) * (size u + size v) := by
  have he := sum_mul_sq_le_sq_mul_sq univ (Sum.elim x y) (Sum.elim u v)
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at he
  simp only [Phase.size_sum,dotProduct]
  exact he

theorem circle_loss (t : ℝ) (j x : I → ℝ) :
    size (x-cs t j*x) + size (sn t j*x) = 2 * (size x - x ⬝ᵥ (cs t j*x)) := by
  simp only [Phase.size_sum,dotProduct,Pi.mul_apply,Pi.sub_apply,cs,sn,← sum_add_distrib,
    ← sum_sub_distrib,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  linear_combination (x i)^2 * Real.sin_sq_add_cos_sq (t*j i)

theorem size_smul (t : ℝ) (x : I → ℝ) : size (t • x) = t^2 * size x := by
  rw [size,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]
  rfl

theorem Spin.compare (h : Spin j A (-B)) (ha : Aᵀ = -A) (t : ℝ) (x : I → ℝ) :
    (Real.sin t * ((B *ᵥ x) ⬝ᵥ x))^2 ≤
      2 * (size x - x ⬝ᵥ (cs t j*x)) *
      ((Real.sin t)^2 * size (B *ᵥ x) + (1+Real.cos t)^2 * size (A *ᵥ x)) := by
  have hp := prism (x-cs t j*x) (sn t j*x) (Real.sin t • (B *ᵥ x))
    (-(1+Real.cos t) • (A *ᵥ x))
  rw [size_smul,size_smul,neg_sq,circle_loss,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,sub_dotProduct,← h.dot ha,mul_sub,sub_add_cancel,dotProduct_comm x] at hp
  exact hp

theorem Spin.normalized (h : Spin j A (-B)) (ha : Aᵀ = -A) (t : ℝ) (x : I → ℝ) (Z : ℝ) :
    (Real.sin t * valueAt x Z B)^2 ≤
      (2 * (size x/Z - (x ⬝ᵥ (cs t j*x))/Z)) *
      ((Real.sin t)^2 * (size (B *ᵥ x)/Z) + (1+Real.cos t)^2 * (size (A *ᵥ x)/Z)) := by
  rw [valueAt,← mul_div_assoc,div_pow,← sub_div,← mul_div_assoc,
    ← mul_div_assoc ((Real.sin t)^2),← mul_div_assoc ((1+Real.cos t)^2),← add_div,
    div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (h.compare ha t x) (sq_nonneg Z)

end Rose
end Surface
end Plaquette
