module

public import Plaquette.CanopyCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Charged profiles can be normalized by a common bound on the side length. -/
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


def Small (f : Grid n d → ℝ) := Funded f 0 (length d / area n d)

theorem flow_small (hn : 2 ≤ n) (s : Finset (Cycle d)) : Small (flow a s) := by
  obtain ⟨f,g,hf,hg,h₁,h₂⟩ := parallel a hn s
  have hc : (s.card:ℝ) ≤ length d := by
    rw [← length_card]
    exact_mod_cast card_le_univ s
  have ht := div_le_div_of_nonneg_right hc (area_pos n d).le
  exact ⟨f,g,hf,hg,h₁.trans ht,h₂.trans ht⟩

variable {T : Type} [Fintype T] {c : Bool → T → ℂ} {e : Bool}
    {u : Grid n d → ℝ} {P D Y w : ℝ}

structure Size (c : Bool → T → ℂ) (P D : ℝ) (n d : ℕ) (Y w : ℝ) : Prop where
  pos : 0 < Y
  coeff : 0 ≤ P
  tiny : 0 < w
  low : w ≤ 1
  basic : ∀ i, P * ∑ t, ‖c i t‖ ≤ Y/2
  energy : 3*price c D * (length d / area n d) ≤ (Y*w)^2/2

theorem Size.plane_fits (h : Size c P D n d Y w) (hn : 2 ≤ n) (j : Cycle d) :
    Fits c P D Y (beam c e (plane a j)) := by
  apply (Canopy.basic a hn j).fits h.coeff h.pos
  · rw [abs_of_pos (inv_pos.mpr (volume_pos n d)),mul_left_comm, mul_inv_cancel₀
      (volume_pos n d).ne',mul_one]
    exact h.basic _
  exact h.energy.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (mul_pos h.pos h.tiny).le (mul_le_of_le_one_right h.pos.le h.low) 2) (by norm_num))

theorem Size.small_fits (h : Size c P D n d Y w) (hu : Small u) :
    Fits c P D (Y*w) (beam c e u) := by
  refine Funded.fits hu h.coeff (mul_pos h.pos h.tiny) ?_ h.energy
  rw [abs_zero,mul_zero,mul_zero]
  exact (half_pos (mul_pos h.pos h.tiny)).le

end Canopy
end Crystal
end Plaquette
