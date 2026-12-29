module

public import Plaquette.OpSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Positive normalized real expectations on the entire electron space.
This common interface is used for a trial, a Gibbs state and rotations. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem norm_vec (x : κ → ℝ) :
    ‖(EuclideanSpace.equiv κ ℝ).symm x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  simp only [sq,dotProduct]
  rfl

theorem norm_form (A : Sq κ) (x : κ → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖^2 * (x ⬝ᵥ x) := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (l2_opNorm_mulVec A ((EuclideanSpace.equiv κ ℝ).symm x)) 2
  rw [norm_vec,mul_pow,norm_vec] at h
  exact h

theorem abs_form (A : Sq κ) (x : κ → ℝ) : |x ⬝ᵥ (A *ᵥ x)| ≤ ‖A‖ * (x ⬝ᵥ x) := by
  let z := (EuclideanSpace.equiv κ ℝ).symm x
  have h := abs_real_inner_le_norm ((EuclideanSpace.equiv κ ℝ).symm (A *ᵥ x)) z
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at h
  refine h.trans ?_
  rw [← norm_vec,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (l2_opNorm_mulVec A z) (norm_nonneg _)

structure Law (μ : Sq κ →ₗ[ℝ] ℝ) : Prop where
  one : μ 1 = 1
  tr : ∀ A, μ Aᵀ = μ A
  pos : ∀ {A}, (∀ x : κ → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) → 0 ≤ μ A

theorem gibbs_law [Nonempty κ] {K : Sq κ} (hK : K.IsSymm) : Law (Gibbs.avg K) :=
  ⟨Gibbs.avg_one hK,Gibbs.avg_sym hK,Gibbs.positive hK⟩

namespace Law

variable {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) {A B : Sq κ}
include h

theorem mono (he : ∀ x : κ → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) : μ A ≤ μ B := by
  rw [← sub_nonneg,← map_sub]
  apply h.pos
  intro x
  rw [sub_mulVec,dotProduct_sub]
  exact sub_nonneg.mpr (he x)

theorem square (A : Sq κ) : 0 ≤ μ (Aᵀ * A) := h.pos fun x => by
  rw [gram_quad]
  exact quad_self _

theorem swap (A B : Sq κ) : μ (Aᵀ * B) = μ (Bᵀ * A) := by
  rw [← h.tr (Aᵀ * B),transpose_mul,transpose_transpose]

theorem cap {r : ℝ} (he : ∀ x : κ → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ r * (x ⬝ᵥ x)) : μ A ≤ r := by
  calc
    _ ≤ μ (r • 1) := h.mono fun x => by simpa only [smul_mulVec,one_mulVec,
      dotProduct_smul,smul_eq_mul] using he x
    _ = _ := by rw [map_smul,h.one,smul_eq_mul,mul_one]

theorem bound (A : Sq κ) : |μ A| ≤ ‖A‖ := by
  refine abs_le.mpr ⟨?_,h.cap fun x => (le_abs_self _).trans (abs_form A x)⟩
  rw [neg_le,← map_neg]
  apply h.cap
  intro x
  rw [neg_mulVec,dotProduct_neg]
  exact (neg_le_abs _).trans (abs_form A x)

theorem squeeze (A B : Sq κ) : μ ((A * B)ᵀ * (A * B)) ≤ ‖A‖^2 * μ (Bᵀ * B) := by
  rw [← smul_eq_mul (‖A‖^2),← map_smul]
  apply h.mono
  intro x
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,gram_quad,gram_quad,← mulVec_mulVec]
  exact norm_form A _

theorem cauchy_sq (A B : Sq κ) : μ (Aᵀ*B)^2 ≤ μ (Aᵀ*A) * μ (Bᵀ*B) := by
  have ht (t : ℝ) :
      0 ≤ μ (Aᵀ*A) - 2*t*μ (Aᵀ*B) + t^2*μ (Bᵀ*B) := by
    have hu := h.square (A - t • B)
    simp only [transpose_sub,transpose_smul,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      map_sub,map_smul,smul_eq_mul,h.swap B A] at hu
    linarith
  rcases (h.square B).eq_or_lt with hc|hc
  · rw [← hc,mul_zero]
    by_cases he : μ (Aᵀ * B) = 0
    · simp [he]
    have hv := ht ((μ (Aᵀ*A)+1)/(2*μ (Aᵀ*B)))
    rw [← hc,mul_zero,add_zero] at hv
    field_simp at hv
    linarith
  · have hv := ht (μ (Aᵀ*B) / μ (Bᵀ*B))
    field_simp at hv
    linarith

theorem cauchy (A B : Sq κ) :
    |μ (Aᵀ*B)| ≤ Real.sqrt (μ (Aᵀ*A)) * Real.sqrt (μ (Bᵀ*B)) := by
  rw [← Real.sqrt_mul (h.square _),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h.cauchy_sq A B)

end Law

end Lattice
end Plaquette
