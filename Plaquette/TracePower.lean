module

public import Plaquette.TwoPoint
public import Plaquette.Tangent
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Power trace comparison for the finite time lattice. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


variable {A B : Sq κ}

theorem mode_diag (h : A.IsSymm) (i : κ) (X : Sq κ) :
    fourier h X i i = mode h i ⬝ᵥ (X *ᵥ mode h i) := by
  rw [fourier_apply,br_rank]

theorem level_pos (h : A.IsSymm) (hp : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (i : κ) : 0 ≤ level h i := by
  have ht := hp (mode h i)
  rwa [← mode_diag,fourier_base,diagonal_apply_eq] at ht

theorem fourier_power (h : A.IsSymm) (n : ℕ) :
    fourier h (A^n) = diagonal ((level h)^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    change fourier h 1 = diagonal (fun _ => 1)
    rw [diagonal_one]
    unfold fourier act
    rw [transpose_transpose,mul_one,unitL]
  | succ n ih =>
    rw [pow_succ,fourier_mul,ih,fourier_base,pow_succ,diagonal_mul_diagonal]
    rfl

theorem trace_pow_mono (n : ℕ) (h : A.IsSymm) (k : B.IsSymm)
    (hp : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (hq : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    (A^n).trace ≤ (B^n).trace := by
  rw [← trace_fourier h,← trace_fourier h (B^n),mixed h k (B^n),fourier_power h,fourier_power k]
  simp only [trace,diag_apply,diagonal_apply_eq,Pi.pow_apply,mixed_diag]
  refine sum_le_sum fun i _ => ?_
  have ht := hq (mode h i)
  rw [← mode_diag,← mode_diag,fourier_base,diagonal_apply_eq,mixed h k B,fourier_base,mixed_diag] at ht
  refine (pow_le_pow_left₀ (level_pos h hp i) ht n).trans ?_
  have he := (convexOn_pow (𝕜 := ℝ) n).map_sum_le (p := level k)
    (fun j _ => sq_nonneg (rotation h k i j)) (row_sum h k i)
    (fun j _ => level_pos k (fun x => (hp x).trans (hq x)) j)
  simpa only [Pi.pow_apply,smul_eq_mul] using he

omit [DecidableEq κ] in
theorem gram_symmetric (A : Sq κ) : (Aᵀ * A).IsSymm := by
  rw [IsSymm,transpose_mul,transpose_transpose]

theorem letter_cost (n : ℕ) (h : ‖B‖ ≤ 1) (A : Sq κ) :
    ((B*A * (B*A)ᵀ)^n).trace ≤ ((Aᵀ*A)^n).trace := by
  rw [trace_switch_pow]
  apply trace_pow_mono _ (gram_symmetric _) (gram_symmetric _)
  · intro x; rw [gram_quad]; exact quad_self _
  intro x
  rw [gram_quad,gram_quad,← mulVec_mulVec]
  exact (norm_form B _).trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg B) h 2) (quad_self _)).trans_eq (by norm_num))

end Time

end Lattice
end Plaquette
