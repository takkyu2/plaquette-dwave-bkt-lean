module

public import Plaquette.CrownLoss
public import Plaquette.Bandwidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The right thermal seminorm and its triangle and multiplication estimates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

def rms (μ : Sq κ →ₗ[ℝ] ℝ) (A : Sq κ) := Real.sqrt (μ (square A))

omit [DecidableEq κ] in
theorem rms_nn (μ : Sq κ →ₗ[ℝ] ℝ) (A : Sq κ) : 0 ≤ rms μ A := Real.sqrt_nonneg _

variable (h : Law μ)
include h

theorem rms_sq (A : Sq κ) : rms μ A ^ 2 = μ (square A) :=
  Real.sq_sqrt (h.square _)

theorem rms_pair (A B : Sq κ) : |μ (Aᵀ * B)| ≤ rms μ A * rms μ B := h.cauchy A B

theorem rms_bound (A : Sq κ) : rms μ A ≤ ‖A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg A),rms,← gram_norm]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (h.bound _))

theorem rms_apply (A : Sq κ) : |μ A| ≤ rms μ A := by
  have hh := h.cauchy 1 A
  simpa only [transpose_one,one_mul,h.one,Real.sqrt_one,rms,square] using hh

theorem rms_add (A B : Sq κ) : rms μ (A+B) ≤ rms μ A + rms μ B := by
  apply le_of_sq_le_sq _ (add_nonneg (rms_nn ..) (rms_nn ..))
  rw [rms_sq h,add_sq,rms_sq h,rms_sq h,square,transpose_add,add_mul,mul_add,mul_add,
    map_add,map_add,map_add,h.swap B A]
  change μ (square A)+μ (Aᵀ*B)+(μ (Aᵀ*B)+μ (square B)) ≤ _
  linarith only [(le_abs_self _).trans (rms_pair h A B)]

omit h [DecidableEq κ] in
theorem rms_scale (x : ℝ) (A : Sq κ) : rms μ (x • A) = |x| * rms μ A := by
  simp only [rms,square,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,map_smul,smul_eq_mul]
  rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem rms_minus (A B : Sq κ) : rms μ (A-B) ≤ rms μ A + rms μ B := by
  have hh := rms_add h A ((-1:ℝ) • B)
  rw [rms_scale,abs_neg,abs_one,one_mul,neg_one_smul,← sub_eq_add_neg] at hh
  exact hh

theorem rms_left (A B : Sq κ) : rms μ (A*B) ≤ ‖A‖*rms μ B := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (rms_nn ..))
  rw [mul_pow,rms_sq h,rms_sq h]
  exact h.squeeze _ _

end Crown
end Plaquette
