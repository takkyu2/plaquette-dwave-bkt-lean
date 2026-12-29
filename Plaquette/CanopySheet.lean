module

public import Plaquette.CanopyFund
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Plane normalization and square sums on a family of parallel planes. -/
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


def area (n d : ℕ) := length d ^ (n-1)

theorem area_pos (n d : ℕ) : 0 < area n d := pow_pos (length_pos d) _

theorem count (d : ℕ) : (Fintype.card (Crystal.Slice a d) : ℝ) = area n d := count_slices _ _

theorem plane_eval (u : Cycle d) (x : Grid n d) :
    plane a u x = if x a = u then (area n d)⁻¹ else 0 := by
  simp [plane,area,sheetAt,mul_ite]

theorem plane_inv {b : Fin n} (hab : a ≠ b) (u : Cycle d) (x : Grid n d) :
    plane a u (step b x) = plane a u x := by simp only [plane_eval,step,ite_eq_right hab]

theorem plane_sq (u : Cycle d) :
    ∑ x, (plane a u x)^2 = 1 / area n d := by
  calc
    _ = ∑ x, (area n d)⁻¹ * plane a u x := by
      refine sum_congr rfl fun x _ => ?_
      rw [plane_eval]; split <;> simp [sq]
    _ = _ := by rw [← Finset.mul_sum,sum_plane,mul_one,one_div]

theorem stack_sq (s : Finset (Cycle d)) :
    (∑ x, ((∑ i ∈ s, plane a i) x)^2) = s.card / area n d := by
  calc
    _ = ∑ x, (area n d)⁻¹ * (∑ i ∈ s, plane a i) x := by
      refine sum_congr rfl fun x _ => ?_
      simp only [Finset.sum_apply,plane_eval,sum_ite_eq]
      split <;> simp [sq]
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_apply]
      rw [sum_comm]
      simp [sum_plane,div_eq_mul_inv,mul_comm]

end Canopy
end Crystal
end Plaquette
