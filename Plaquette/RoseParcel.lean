module

public import Plaquette.RoseHalf
public import Plaquette.RoseFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A linear bound in the plane gradient scale for any sum of near currents. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {d : ℕ} {S : Type} [Fintype S]
open Crystal
open Flow (length length_pos length_card)

variable {φ : Form I} {V : Planes I d} {B w : ℝ}


theorem bundle (V : Planes I d) (s : Finset (Cycle d)) :
    (∑ i ∈ s, edge V i) =
      wedge (V 0) (∑ i ∈ s, grad V i) + ∑ i ∈ s, wedge (V i - V 0) (grad V i) := by
  rw [wedge_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_wedge,add_sub_cancel,grad,wedge_sub,wedge_self,sub_zero]
  rfl

theorem Test.near (h : Test φ V B w) (s : Finset (Cycle d)) (hw : 0 ≤ w)
    (hL : length d * w ≤ B) :
    Cost h (∑ i ∈ s, edge V i) ((1+B)*w) := by
  rw [bundle]
  have hc : (s.card : ℝ) ≤ length d := by rw [← length_card]; exact_mod_cast card_le_univ _
  have hb := (mul_le_mul_of_nonneg_right hc hw).trans hL
  refine ((Cost.pair (h.unit 0) (h.many s)).add
    (Cost.sum (fun i _ => Cost.pair (h.diff i 0) (h.diff (i+1) i))
      (mul_nonneg hw hw))).weaken ?_
  linarith only [mul_le_mul_of_nonneg_right hb hw]

end Rose
end Surface
end Plaquette
