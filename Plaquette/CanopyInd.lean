module

public import Plaquette.CanopySpan
public import Plaquette.CanopyStack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Controlling an individual plane by the plane differences and the uniform mode. -/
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


theorem side_area (n d : ℕ) (hn : 0 < n) :
    area n d * length d = volume n d := by
  rw [volume_count,area,← pow_succ,Nat.sub_add_cancel hn]

theorem plane_tot (x : Grid n d) :
    ∑ v, plane a v x = (area n d)⁻¹ := by
  simp only [plane_eval,sum_ite_eq,mem_univ,ite_true]

theorem single_pay (u : Cycle d) :
    Pay (fun x => plane a u x - (volume n d)⁻¹) (length d / area n d) := by
  intro f
  have hm := sum_le_sum (s := univ) fun (v : Cycle d) _ => plane_pay a u v f
  rw [← Finset.mul_sum,sum_const,nsmul_eq_mul,card_univ,length_card,sum_comm] at hm
  have hs : (area n d)⁻¹ = length d * (volume n d)⁻¹ := by
    rw [← side_area n d (Nat.zero_lt_of_lt a.isLt)]
    have hS := area_pos n d
    have hL := length_pos d
    field_simp
  have hx (x : Grid n d) :
      ∑ v : Cycle d, (plane a u - plane a v) x * f x =
        length d * ((plane a u x - (volume n d)⁻¹) * f x) := by
    rw [← Finset.sum_mul]
    simp only [Pi.sub_apply,sum_sub_distrib,sum_const,card_univ,length_card,nsmul_eq_mul,
      plane_tot,hs]
    ring
  simp only [hx,← Finset.mul_sum] at hm
  rw [mul_left_comm] at hm
  exact le_of_mul_le_mul_left hm (length_pos d)

end Canopy
end Crystal
end Plaquette
