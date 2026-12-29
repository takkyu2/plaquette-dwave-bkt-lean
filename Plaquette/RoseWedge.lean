module

public import Plaquette.RoseTag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The real alternating pair current at two sites. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]


def wedge (x y : Pair I) : Insert I :=
  act (x false) * act (y true) - act (x true) * act (y false)

theorem wedge_neg (x y : Pair I) : wedge y x = - wedge x y := by
  rw [wedge,wedge,neg_sub,(act_comm (x false) (y true)).eq,(act_comm (x true) (y false)).eq]

theorem wedge_self (x : Pair I) : wedge x x = 0 := by
  rw [wedge,(act_comm (x false) (x true)).eq,sub_self]

theorem wedge_sub (x y z : Pair I) : wedge x (y-z) = wedge x y - wedge x z := by
  simp only [wedge,Pi.sub_apply,map_sub,mul_sub]
  abel

theorem sub_wedge (x y z : Pair I) : wedge (x-y) z = wedge x z - wedge y z := by
  simp only [wedge,Pi.sub_apply,map_sub,sub_mul]
  abel

theorem wedge_sum {J : Type} (s : Finset J) (x : Pair I) (y : J → Pair I) :
    wedge x (∑ j ∈ s, y j) = ∑ j ∈ s, wedge x (y j) := by
  simp only [wedge,Finset.sum_apply,map_sum,Finset.mul_sum,sum_sub_distrib]

theorem wedge_comm (x y z t : Pair I) : Commute (wedge x y) (wedge z t) := by
  unfold wedge
  repeat' first | apply Commute.sub_left | apply Commute.sub_right |
    apply Commute.mul_left | apply Commute.mul_right | exact act_comm _ _

end Rose
end Surface
end Plaquette
