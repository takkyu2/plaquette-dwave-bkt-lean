module

public import Plaquette.LightMass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Cooling scales and two thermal costs, with dimension displayed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal.Light.Aurora
open Filter Topology Real
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d N : ℕ} {b g β α : ℝ}

def start (n d : ℕ) : ℝ := if n = 2 then 10^4*Sheet.effort (d+1) else 100
def loss (n : ℕ) : ℝ := if n = 2 then 0.000006 else 0.0011
def middle (n : ℕ) : ℝ := if n = 2 then 0.0000061 else 0.000043

theorem hot (n d : ℕ) : 100 ≤ start n d := by
  unfold start
  split <;> linarith only [Sheet.effort_one (d+1)]

theorem log_min (hd : 10^24 ≤ d) : 2 ≤ Sheet.effort (d+1) := by
  have he : 10^24 ≤ (d:ℝ) := by exact_mod_cast hd
  have ht : 1 ≤ Real.log (((d+1:ℕ):ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    push_cast
    linarith only [Real.exp_one_lt_d9,he]
  unfold Sheet.effort
  linarith only [ht]

theorem allowance (hd : 10^24 ≤ d) (hc : start n d ≤ b) :
    28 ≤ b*(260*loss n-0.00001) := by
  unfold start at hc
  unfold loss
  split at hc <;> rename_i h <;> simp only [h,ite_true,ite_false] <;>
    linarith only [hc,log_min hd]

theorem thermal (hc : 100*start n d ≤ b) :
    1.001/4*tempCost n d+0.000002 ≤ b * middle n := by
  unfold start at hc
  unfold middle tempCost
  split at hc <;> rename_i h <;> simp only [h,ite_true,ite_false] <;>
    linarith only [hc,Sheet.effort_one (d+1)]

end Crystal.Light.Aurora
end Plaquette
