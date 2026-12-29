module

public import Plaquette.TideWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Ordered correlations of skew matrices have a definite sign. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]


def Current (E : I → I → Sq κ) (A B : Rose.Pair I) :=
  weigh E (A false) (B true) - weigh E (A true) (B false)

omit [DecidableEq κ] in
theorem skew_nonpos {A M N : Sq κ} (h : Aᵀ = -A) :
    (A * (M * Mᵀ) * A * (N * Nᵀ)).trace ≤ 0 := by
  let P := Mᵀ * A * N
  have hp : 0 ≤ (Pᵀ * P).trace := by
    simp only [Matrix.trace]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _
  have ht : (Pᵀ * P).trace = - (A * (M * Mᵀ) * A * (N * Nᵀ)).trace := by
    unfold P
    simp only [transpose_mul,transpose_transpose,h,mul_neg,neg_mul,trace_neg,Matrix.mul_assoc]
    rw [trace_mul_comm Nᵀ]
    simp only [Matrix.mul_assoc]
  exact neg_nonneg.mp (ht ▸ hp : 0 ≤ - (A * (M * Mᵀ) * A * (N * Nᵀ)).trace)


end Tide
end Surface
end Plaquette
