module

public import Plaquette.GainMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local deletion and one-point insertion estimates for sums of the positive reciprocal weights. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable {d : α → ℝ} {w : α → ℂ}

variable [DecidableEq α]

theorem Sparse.quot (h : Sparse G d D) (hw : ∀ x ∈ D, ‖w x‖ ≤ d x)
    (ha : A ⊆ D) (hb : B ⊆ D) : ‖quotGas G w B A‖ ≤ fee d B := by
  rw [quotGas,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.nonzero hw ha)),mul_comm]
  exact h.deletion hw ha hb

theorem Sparse.insert_norm (h : Sparse G d D) (hw : ∀ x ∈ D, ‖w x‖ ≤ d x)
    (ha : A ⊆ D) (hx : x ∈ A) :
    ‖gas G w A/gas G w (A.erase x)-1‖ ≤ 2*d x := by
  have hh := (erase_subset x A).trans ha
  have hi := gas_insert hh (notMem_erase _ _) G w
  rw [insert_erase hx] at hi
  rw [hi,add_div,div_self (h.nonzero hw hh),add_sub_cancel_left,mul_div_assoc,norm_mul]
  change ‖w x‖ * ‖quotGas G w (hood G D x) (A.erase x)‖ ≤ _
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul (hw x (ha hx))
    ((h.quot hw hh (filter_subset ..)).trans (h.near (ha hx))) (norm_nonneg _) (h.nonneg x (ha hx))

theorem Sparse.heap_delete (h : Sparse G d D) (ha : A ⊆ D) (hb : B ⊆ D) :
    ∑ U ∈ A.powerset, heap G d U ≤
      fee d B * ∑ U ∈ (A \ B).powerset, heap G d U := by
  have hh : A \ B ⊆ D := sdiff_subset.trans ha
  rw [heap_total h ha,heap_total h hh,← div_eq_mul_inv,le_div_iff₀
    (norm_pos_iff.mpr (h.nonzero h.admissible hh)),mul_comm,← div_eq_mul_inv,← norm_div]
  exact h.quot h.admissible ha hb

theorem Sparse.heap_occurs (h : Sparse G d D) (ha : A ⊆ D) (hx : x ∈ A) :
    (∑ U ∈ A.powerset, heap G d U) - (∑ U ∈ (A.erase x).powerset, heap G d U) ≤
      2*d x * ∑ U ∈ A.powerset, heap G d U := by
  have hh := h.insert_norm h.admissible ha hx
  have he := (abs_norm_sub_norm_le _ _).trans hh
  rw [norm_one,norm_div] at he
  have hp := norm_pos_iff.mpr (h.nonzero h.admissible ha)
  rw [heap_total h ha,heap_total h ((erase_subset _ _).trans ha)]
  rw [← div_eq_mul_inv,le_div_iff₀ hp,sub_mul,inv_mul_cancel₀ hp.ne',
    inv_mul_eq_div]
  linarith only [(abs_le.mp he).1]

end Polymer
end Plaquette
