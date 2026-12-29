module

public import Plaquette.FuseSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Independent gases of weights on possibly overlapping supports have additive deletion budgets. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α] {d e : α → ℝ} {f g : Finset α → ℝ}

def both (f g : Finset α → ℝ) := fuse (fun A B => f A * g B)

theorem both_bulk (f g : Finset α → ℝ) (D : Finset α) :
    bulk (both f g) D = bulk f D * bulk g D := by
  unfold bulk both
  rw [fuse_total,sum_mul]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm

theorem Law.both (h : Law G D f d) (k : Law G D g e) :
    Law G D (Polymer.both f g) (d+e) := by
  refine ⟨fun _ ha => fuse_nonneg (fun _ hu _ hv =>
    mul_nonneg (h.nonneg _ (hu.trans ha)) (k.nonneg _ (hv.trans ha))),
    by simp [Polymer.both,h.unit,k.unit],?_,?_,?_⟩
  · intro A ha B hb he
    refine fuse_split he.disjoint _ (fun X hx Y hy U hu V hv => ?_)
    rw [h.split _ (hx.trans ha) _ (hy.trans hb) (he.sub hx hy),
        k.split _ (hu.trans ha) _ (hv.trans hb) (he.sub hu hv)]
    ring

  · intro A ha B hb
    rw [both_bulk,both_bulk]
    have ht := mul_le_mul (h.drop _ ha _ hb) (k.drop _ ha _ hb) (k.pos ha).le
      (mul_pos (fee_pos ..) (h.pos (sdiff_subset.trans ha))).le
    refine ht.trans_eq ?_
    rw [mul_mul_mul_comm,fee,fee,fee,← Real.exp_add,← mul_add]
    simp [sum_add_distrib]
  intro A ha x hx
  rw [both_bulk,both_bulk,Pi.add_apply]
  have hp := sub_nonneg.mpr (h.mono (erase_subset x A) ha)
  have hq := sub_nonneg.mpr (k.mono (erase_subset x A) ha)
  linarith only [mul_nonneg hp hq,mul_le_mul_of_nonneg_right (h.occurs _ ha _ hx) (k.pos ha).le,
    mul_le_mul_of_nonneg_left (k.occurs _ ha _ hx) (h.pos ha).le]

end Polymer
end Plaquette
