module

public import Plaquette.CubeGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! Discrete summation by parts in each of the three independent coordinates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


theorem cube_sumX (f : Profile d) :
    ∑ x, f x = ∑ j, ∑ k, ∑ i, f ![i,j,k] := by
  rw [cube_sum,sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cube_sumY (f : Profile d) :
    ∑ x, f x = ∑ i, ∑ k, ∑ j, f ![i,j,k] := by
  rw [cube_sum]
  exact sum_congr rfl fun _ _ => sum_comm

variable (x : Cube d) {k : ℕ} (hk : k ≤ d) (f : Profile d)

include hk in
theorem throughX (B C : Cycle d → ℝ) :
    product (tile (send (x 0) k) B C) (gradient f 0) =
      product (tile (rho (x 0) k) B C) f -
      product (tile (rho (x 0) (k+1)) B C) f := by
  simp only [product,cube_sumX,gradient,shiftX]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  have he := send_cost (x 0) hk (fun u => f ![u,v,w])
  rw [← sum_sub_distrib,← sub_eq_zero,← sum_sub_distrib]
  have hh := congrArg (fun z => B v * C w * z) (sub_eq_zero.mpr he)
  simp only [← sum_sub_distrib,Finset.mul_sum,mul_zero] at hh
  refine Eq.trans (sum_congr rfl fun u _ => ?_) hh
  simp [tile]; ring

include hk in
theorem throughY (A C : Cycle d → ℝ) :
    product (tile A (send (x 1) k) C) (gradient f 1) =
      product (tile A (rho (x 1) k) C) f -
      product (tile A (rho (x 1) (k+1)) C) f := by
  simp only [product,cube_sumY,gradient,shiftY]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  have he := send_cost (x 1) hk (fun v => f ![u,v,w])
  rw [← sum_sub_distrib,← sub_eq_zero,← sum_sub_distrib]
  have hh := congrArg (fun z => A u * C w * z) (sub_eq_zero.mpr he)
  simp only [← sum_sub_distrib,Finset.mul_sum,mul_zero] at hh
  refine Eq.trans (sum_congr rfl fun v _ => ?_) hh
  simp [tile]; ring

include hk in
theorem throughZ (A B : Cycle d → ℝ) :
    product (tile A B (send (x 2) k)) (gradient f 2) =
      product (tile A B (rho (x 2) k)) f -
      product (tile A B (rho (x 2) (k+1))) f := by
  simp only [product,cube_sum,gradient,shiftZ]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  have he := send_cost (x 2) hk (fun w => f ![u,v,w])
  rw [← sum_sub_distrib,← sub_eq_zero,← sum_sub_distrib]
  have hh := congrArg (fun z => A u * B v * z) (sub_eq_zero.mpr he)
  simp only [← sum_sub_distrib,Finset.mul_sum,mul_zero] at hh
  refine Eq.trans (sum_congr rfl fun w _ => ?_) hh
  simp [tile]; ring

end Flow

end Crystal
end Plaquette
