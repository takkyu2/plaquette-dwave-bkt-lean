module

public import Plaquette.RoseTariff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The half-turn current and the exact difference identity. -/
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


def half (d : ℕ) : Cycle d := ((d+1 : ℕ) : Cycle d)

theorem full (d : ℕ) : half d + half d = 0 := by
  rw [half,← Nat.cast_add,← two_mul]
  exact ZMod.natCast_self _

def edge (V : Planes I d) (i : Cycle d) := wedge (V i) (V (i+1))
def span (V : Planes I d) (i : Cycle d) := wedge (V i) (V (i+half d))
def defect (V : Planes I d) (i : Cycle d) :=
  -wedge (V (i+1)-V (i+half d)) (V i-V (i+half d+1))

theorem span_half (V : Planes I d) (i : Cycle d) : span V (i+half d) = -span V i := by
  rw [span,span,add_assoc,full,add_zero,wedge_neg]

theorem different (V : Planes I d) (i : Cycle d) :
    span V (i+1) - span V i = edge V (i+half d) - edge V i + defect V i := by
  rw [span,span,edge,edge,defect,add_right_comm i 1 (half d),sub_wedge,wedge_sub,wedge_sub,
    wedge_neg (V i) (V (i+1)),wedge_neg (V i) (V (i+half d))]
  abel

theorem Test.span (h : Test φ V B w) (i : Cycle d) :
    Cost h (Rose.span V i) w := by
  have ht := Cost.pair (h.unit i) (h.diff (i+half d) i)
  rwa [wedge_sub,wedge_self,sub_zero,one_mul] at ht

theorem Test.defect (h : Test φ V B w) (i : Cycle d) :
    Cost h (Rose.defect V i) (w*w) :=
  (Cost.pair (h.diff _ _) (h.diff _ _)).neg

end Rose
end Surface
end Plaquette
