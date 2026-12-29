module

public import Plaquette.CanopySheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A volume-uniform test against the difference of two parallel planes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror Tensor
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]

open Flow (length length_pos length_card)
open Layer (plane sheetAt count_slices volume_count sum_sheet sum_plane)
variable (a : Fin n)


theorem sheet_read (u : Cycle d) (f : Grid n d → ℝ) :
    area n d * (∑ x, plane a u x * f x) = ∑ t, f (cell a u t) := by
  simp only [plane,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,sum_sheet]
  rw [← mul_assoc,area,mul_inv_cancel₀ (pow_pos (length_pos d) _).ne',one_mul]

theorem plane_pay (u v : Cycle d) : Pay (plane a u - plane a v) (length d / area n d) := by
  intro f
  have hL := length_pos d
  have hS := area_pos n d
  let y := ∑ x, (plane a u - plane a v) x * f x
  have hy : area n d * y = ∑ t, Layer.diff a u v f t := by
    simp only [y,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_sub,sheet_read,Layer.diff]
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (Layer.diff a u v f)
  simp only [one_mul,one_pow,sum_const,card_univ,count,nsmul_eq_mul,mul_one,← hy] at ht
  have hq := mul_le_mul_of_nonneg_left (Layer.line_loss a u v f) hS.le
  change 2*y ≤ _
  rw [← sub_le_iff_le_add,le_div_iff₀ hS]
  apply le_of_mul_le_mul_left _ hL
  linarith only [ht,hq,sq_nonneg (length d - area n d * y),
    mul_nonneg hS.le (sum_nonneg (s := univ) fun t _ => sq_nonneg (Layer.diff a u v f t))]

end Canopy
end Crystal
end Plaquette
