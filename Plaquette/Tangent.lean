module

public import Plaquette.Thermo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-sided trace comparison using only the Gibbs state at the
perturbed endpoint. The two eigenbases need not coincide. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace

namespace Plaquette
namespace Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K H : Sq ι}
    (h : K.IsSymm) (k : H.IsSymm)

def rotation := (Q h)ᵀ * Q k

theorem rotation_unit : rotation h k * (rotation h k)ᵀ = 1 := by
  rw [rotation,transpose_mul,transpose_transpose,mul_assoc,← mul_assoc (Q k),unitR,
    one_mul,unitL]

theorem mixed (A : Sq ι) :
    fourier h A = rotation h k * fourier k A * (rotation h k)ᵀ := by
  conv_lhs => rw [← inverse_fourier k A]
  simp only [rotation,fourier,inverse,act,transpose_transpose,transpose_mul,mul_assoc]

theorem mixed_diag (D : Sq ι) (v : ι → ℝ) (i : ι) :
    (D * diagonal v * Dᵀ) i i = ∑ j, D i j ^ 2 * v j :=
  by rw [Matrix.mul_apply]; exact sum_congr rfl fun j _ => by rw [mul_diagonal,transpose_apply]; ring

theorem row_sum (i : ι) : ∑ j, rotation h k i j ^ 2 = 1 := by
  have he := congrFun (congrFun (rotation_unit h k) i) i
  simpa only [Matrix.mul_apply,transpose_apply,← sq,one_apply_eq] using he

theorem fourier_scalar (s : ℝ) : fourier h (s • 1) = s • (1 : Sq ι) := by
  rw [fourier,act,transpose_transpose,Matrix.mul_smul,mul_one,Matrix.smul_mul,unitL]

include h k in
theorem tangent (c : ℝ) :
    (exp K * ((1+c) • 1 - (K-H))).trace ≤ Real.exp c * (exp H).trace := by
  rw [trace_weighted h,← trace_fourier h (exp H),mixed h k (exp H),fourier_exp k,
    fourier_sub,fourier_sub,fourier_scalar,fourier_base,mixed h k H,fourier_base]
  simp only [trace,diag_apply,mixed_diag,Matrix.sub_apply,Matrix.smul_apply,one_apply_eq,
    smul_eq_mul,mul_one,diagonal_apply_eq,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he (j : ι) : Real.exp (level h i) *
      (rotation h k i j ^ 2 * (1 + c - level h i + level k j)) ≤
        Real.exp c * (rotation h k i j ^ 2 * Real.exp (level k j)) := by
    have hl : (1+c-level h i+level k j) * Real.exp (level h i) ≤
        Real.exp c * Real.exp (level k j) := by
      rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_add,← Real.exp_sub]
      linarith [Real.add_one_le_exp (c+level k j-level h i)]
    convert mul_le_mul_of_nonneg_left hl (sq_nonneg (rotation h k i j)) using 1 <;> ring
  refine le_trans ?_ (sum_le_sum fun j _ => he j)
  rw [← Finset.mul_sum]
  apply le_of_eq
  congr 1
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,row_sum]
  ring

end Tensor

namespace Gibbs
open Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K H : Sq ι}

theorem endpoint (h : K.IsSymm) (k : H.IsSymm) {c : ℝ} (he : avg K (K-H) ≤ c) :
    (exp K).trace ≤ Real.exp c * (exp H).trace := by
  refine le_trans ?_ (tangent h k c)
  have hl := (div_le_iff₀ (exp_trace_pos h)).mp he
  rw [mul_sub,Matrix.mul_smul,mul_one,trace_sub,trace_smul,smul_eq_mul]
  linarith

end Gibbs
end Plaquette
