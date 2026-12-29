module

public import Plaquette.CanopySheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Unit currents across any chosen collection of parallel planes. -/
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


def flow (s : Finset (Cycle d)) :=
  ∑ i ∈ s, (plane a (i+1) - plane a i)

theorem flow_sum (s : Finset (Cycle d)) : ∑ x, flow a s x = 0 := by
  simp only [flow,Finset.sum_apply,Pi.sub_apply]
  rw [sum_comm]
  simp [sum_sub_distrib,sum_plane]

theorem shift_plane (i : Cycle d) (x : Grid n d) :
    plane a (i+1) (step a x) = plane a i x := by simp [plane_eval,step]

theorem flow_grad (s : Finset (Cycle d)) (f : Grid n d → ℝ) :
    ∑ x, flow a s x * f x = ∑ x, (∑ i ∈ s, plane a i) x * (f (step a x) - f x) := by
  simp only [flow,Finset.sum_apply,Pi.sub_apply,Finset.sum_mul]
  simp only [sub_mul,mul_sub]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_sub_distrib,sum_sub_distrib]
  have he := Equiv.sum_comp (advance a d) (fun x => plane a (i+1) x * f x)
  change ∑ x, plane a (i+1) (step a x) * f (step a x) = _ at he
  simp only [shift_plane] at he
  rw [he]

theorem flow_sq (s : Finset (Cycle d)) :
    (∑ x, (flow a s x)^2) ≤ 4*(s.card/area n d) := by
  let m := ∑ i ∈ s, plane a i
  let v := ∑ i ∈ s, plane a (i+1)
  have hv : ∑ x, (v x)^2 = ∑ x, (m x)^2 := by
    rw [← Equiv.sum_comp (advance a d) (fun x => (v x)^2)]
    change ∑ x, (v (step a x))^2 = _
    simp only [v,m,Finset.sum_apply,shift_plane]
  have hh : flow a s = v-m := Finset.sum_sub_distrib _ _
  rw [hh,← stack_sq a]
  change _ ≤ 4*∑ x, (m x)^2
  refine le_trans (b:=2*((∑ x, (v x)^2)+(∑ x, (m x)^2))) ?_ (by rw [hv]; linarith)
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Pi.sub_apply]
  linarith only [sq_nonneg (v x + m x)]

end Canopy
end Crystal
end Plaquette
