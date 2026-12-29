module

public import Plaquette.Spectral
public import Plaquette.Gauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An energy estimate in an arbitrary finite Gibbs state. No gap of the full
Hamiltonian is assumed. In this file K denotes the *exponent* of the state. -/

@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
namespace Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Sq ι} (h : K.IsSymm)

theorem fourier_mul (A B : Sq ι) :
    fourier h (A * B) = fourier h A * fourier h B := by
  simp only [fourier,act,transpose_transpose,mul_assoc]
  rw [← mul_assoc (Q h),unitR,one_mul]

theorem fourier_sub (A B : Sq ι) :
    fourier h (A - B) = fourier h A - fourier h B := by
  simp only [fourier,act,mul_sub,sub_mul]

theorem fourier_transpose (A : Sq ι) :
    fourier h Aᵀ = (fourier h A)ᵀ := by
  simp only [fourier,act,transpose_mul,transpose_transpose,mul_assoc]

theorem fourier_base : fourier h K = diagonal (level h) := by
  have ha : K * Q h = Q h * diagonal (level h) := by
    ext i j
    rw [mul_diagonal,Matrix.mul_apply',mul_comm]
    exact congrFun (mode_eigen h j) i
  rw [fourier,act,transpose_transpose,mul_assoc,ha,← mul_assoc,unitL,one_mul]

theorem fourier_exp : fourier h (exp K) = diagonal (fun i => Real.exp (level h i)) := by
  let u : (Sq ι)ˣ := ⟨(Q h)ᵀ,Q h,unitL h,unitR h⟩
  have he (A : Sq ι) : fourier h A = ↑u * A * ↑u⁻¹ := by
    rw [fourier,act,transpose_transpose]
    rfl
  rw [he,← Matrix.exp_units_conj,← he,fourier_base,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Real.exp_eq_exp_ℝ]
  exact map_exp (Pi.evalRingHom (fun _ : ι => ℝ) i) (continuous_apply i) _

theorem trace_fourier (A : Sq ι) : (fourier h A).trace = A.trace := by
  rw [fourier,act,transpose_transpose,trace_mul_cycle,unitR,one_mul]

theorem trace_weighted (A : Sq ι) :
    (exp K * A).trace = ∑ i, Real.exp (level h i) * fourier h A i i := by
  rw [← trace_fourier h,fourier_mul,fourier_exp]
  simp only [trace,diag_apply,diagonal_mul]

include h in
theorem gibbs_inequality (A : Sq ι) (t : ℝ) :
    (exp K * (Aᵀ * (K*A-A*K - t • A))).trace ≤
      Real.exp (-t) * (exp K * (A * Aᵀ)).trace := by
  have ht : fourier h (t • A) = t • fourier h A := by
    simp only [fourier,act,Matrix.mul_smul,Matrix.smul_mul]
  rw [trace_weighted h,trace_weighted h]
  simp only [fourier_mul,fourier_sub,fourier_base,fourier_transpose,ht]
  simp only [Matrix.mul_apply (M := (fourier h A)ᵀ),Matrix.mul_apply (M := fourier h A)
    (N := (fourier h A)ᵀ),transpose_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,diagonal_mul,mul_diagonal,Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have he : (level h i - level h j - t) * Real.exp (level h j) ≤
      Real.exp (-t) * Real.exp (level h i) := by
    rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_add,← Real.exp_sub,
      show -t + level h i - level h j = level h i - level h j - t by ring]
    linarith [Real.add_one_le_exp (level h i - level h j - t)]
  convert mul_le_mul_of_nonneg_right he (sq_nonneg (fourier h A i j)) using 1 <;> ring

end Tensor

open Tensor
namespace Gibbs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Sq ι}

def avg (K : Sq ι) : Sq ι →ₗ[ℝ] ℝ where
  toFun A := (exp K * A).trace / (exp K).trace
  map_add' A B := by rw [mul_add,trace_add,add_div]
  map_smul' r A := by rw [Matrix.mul_smul,trace_smul]; simp [mul_div_assoc]

variable [Nonempty ι] (h : K.IsSymm)
include h

theorem avg_one : avg K 1 = 1 := by
  change (exp K * 1).trace / _ = _
  rw [mul_one,div_self (exp_trace_pos h).ne']

theorem avg_le {A : Sq ι} {c : ℝ} (hb : Bound A c) : avg K A ≤ c :=
  (div_le_iff₀ (exp_trace_pos h)).mpr (symmetric_insertion hb h)

theorem passive (A : Sq ι) (t : ℝ) :
    avg K (Aᵀ * (K * A - A * K - t • A)) ≤ Real.exp (-t) * avg K (A * Aᵀ) := by
  simp only [avg,LinearMap.coe_mk,AddHom.coe_mk,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (gibbs_inequality h A t) (exp_trace_pos h).le

theorem positive {A : Sq ι} (ha : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) :
    0 ≤ avg K A := by
  apply div_nonneg _ (exp_trace_pos h).le
  rw [trace_weighted h]
  refine sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_
  rw [fourier_apply,br_rank]
  exact ha _

theorem avg_square (A : Sq ι) : 0 ≤ avg K (Aᵀ * A) := by
  apply positive h
  intro x
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  exact sum_nonneg fun i _ => mul_self_nonneg _

omit [Nonempty ι] in
theorem avg_sym (A : Sq ι) : avg K Aᵀ = avg K A := by
  change (exp K * Aᵀ).trace / _ = (exp K * A).trace / _
  rw [trace_weighted h,trace_weighted h,fourier_transpose]
  rfl

end Gibbs
end Plaquette
