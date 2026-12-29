module

public import Plaquette.CanopyInd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Spatial costs of the three kinds of fields used in the twist inequality. -/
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


theorem sideways (hn : 2 ≤ n) : ∃ b : Fin n, a ≠ b := by
  by_cases ha : a.val = 0
  · exact ⟨⟨1,hn⟩,fun he => by simp [he] at ha⟩
  exact ⟨⟨0,by omega⟩,fun he => ha (congrArg Fin.val he)⟩

theorem basic (hn : 2 ≤ n) (u : Cycle d) :
    Funded (plane a u) (volume n d)⁻¹ (length d / area n d) := by
  obtain ⟨b,hb⟩ := sideways a hn
  refine fund b (plane_inv a hb u) ?_ (single_pay a u) ?_
  · rw [sum_sub_distrib,sum_plane,sum_const,nsmul_eq_mul,card_univ]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (volume_pos n d).ne').symm
  rw [plane_sq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by unfold Flow.length; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
    (area_pos n d).le

theorem far (hn : 2 ≤ n) (u v : Cycle d) :
    Funded (plane a u - plane a v) 0 (length d / area n d) := by
  obtain ⟨b,hb⟩ := sideways a hn
  refine fund b (fun x => by simp only [Pi.sub_apply,plane_inv a hb]) ?_ ?_ ?_
  · simp [sum_sub_distrib,sum_plane]
  · simpa only [sub_zero] using plane_pay a u v
  have hb' : (∑ x, (plane a u - plane a v) x ^ 2) ≤
      2*((∑ x, plane a u x ^ 2)+(∑ x, plane a v x ^ 2)) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [Pi.sub_apply]
    linarith only [sq_nonneg (plane a u x + plane a v x)]
  rw [plane_sq,plane_sq] at hb'
  refine hb'.trans ?_
  rw [← add_div,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by unfold Flow.length; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
    (area_pos n d).le

theorem parallel (hn : 2 ≤ n) (s : Finset (Cycle d)) :
    Funded (flow a s) 0 (s.card / area n d) := by
  obtain ⟨b,hb⟩ := sideways a hn
  refine fund b (fun x => by simp only [flow,Finset.sum_apply,Pi.sub_apply,plane_inv a hb])
    (by simpa only [sub_zero] using flow_sum a s) ?_ (flow_sq a s)
  intro f
  simp only [sub_zero,flow_grad]
  simpa only [stack_sq] using gradient a (∑ i ∈ s, plane a i) f

end Canopy
end Crystal
end Plaquette
