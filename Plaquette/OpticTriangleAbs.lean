module

public import Plaquette.OpticAbsoluteDecay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Summability of the kernel in the two times separately, uniformly in the bin count. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real Seven.Prism
set_option synthInstance.maxSize 4096
variable {m : ℕ} {δ : ℝ}

theorem triangle_decay (h : Mesh m δ) :
    triangle m δ (fun t => Real.exp (-t*0.0116)) ≤ 100 := by
  have hh := mul_pos h.fine (by norm_num : (0:ℝ) < 0.0116)
  have hp := h.fine
  have hx := coeff_bound hh
  have hc := hx.1
  have ht : 0 ≤ 1-Real.exp (-(δ*0.0116))^m := sub_nonneg.mpr
    (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith only [hh])))
  rw [triangle_eq h.pos hh]
  exact (sub_le_self _ (by positivity)).trans (by linarith only [hx.2.1])

theorem triangle_abs (l : Levels) (h : Mesh m δ) :
    triangle m δ (fun t => |shape l t|) ≤ 800 := by
  have hp := h.fine
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (triangle_decay h)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by norm_num))
  rw [← triangle_scale,triangle,triangle,Surface.sumsOver,Surface.sumsOver]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => sum_le_sum fun i hi => shape_decay l ?_) hp.le) (Nat.cast_nonneg _)
  have he : (i:ℝ) ≤ j := by exact_mod_cast (mem_range.mp hi).le
  exact mul_nonneg hp.le (sub_nonneg.mpr he)

end Optic
end Mol
end Plaquette
