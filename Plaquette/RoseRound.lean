module

public import Plaquette.RoseArc
public import Plaquette.RoseStripe
public import Plaquette.RoseFault
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The multi-block sum estimate with no normalization by the number of blocks. -/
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

variable {φ : Form I} {U : S → Planes I d} {B w : ℝ}

variable {C : ℝ}


def spanPrice (B C : ℝ) := 32 * allowance B C + 2 * (C+B)*(B*B)

def rate (B C : ℝ) := spanPrice B C + 4*B

namespace Input

variable (h : Input φ U B C w)
include h

theorem halfArc (i : Cycle d) :
    4 * sep φ (across U i) (across U i) ≤ spanPrice B C * (w*w) * Fintype.card S := by
  let s := arc (i+half d)
  let t := arc i
  have ha := h.psd.minus (h.near_mem s) (h.near_mem t)
  have hp := h.psd.plus (h.psd.space.sub_mem (h.near_mem s) (h.near_mem t)) (h.fault_mem t)
  rw [← long_arc] at hp
  simp only [map_sub,map_neg,LinearMap.sub_apply,LinearMap.neg_apply] at hp ha
  unfold spanPrice
  linarith only [hp,ha,h.edges s,h.edges t,h.errors t]

theorem round (i : Cycle d) :
    total φ (pairSpan U i) (pairSpan U i) ≤ rate B C * (w*w) * Fintype.card S := by
  have hd (s : S) : Cost (h.tests s) (pairSpan U i s) (w+w) :=
    ((h.tests s).span (i+1)).add ((h.tests s).span i)
  have hp : sep φ (pairSpan U i) (pairSpan U i) ≤
      2 * (sep φ (across U (i+1)) (across U (i+1)) + sep φ (across U i) (across U i)) :=
    h.psd.plus (h.psd.span_mem _) (h.psd.span_mem _)
  rw [sep_eq] at hp
  unfold rate
  linarith only [hp,h.halfArc i,h.halfArc (i+1),(abs_le.mp (h.diag hd)).2]

end Input

end Rose
end Surface
end Plaquette
