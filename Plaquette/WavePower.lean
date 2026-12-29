module

public import Plaquette.ToneAxis
public import Plaquette.WaveSpec
public import Plaquette.GrowFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! A single sharp power law bounds every separation through the diameter. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096


open Real Horizon
variable {K s α : ℝ} {n : ℕ} {x y : Site n}

theorem gain_power (hK : 1000 ≤ K) (x y : Site n) :
    let f := gain K x y * (1+(R (x-y):ℝ))^(-eta K)
    0.99 ≤ f ∧ f ≤ 1.01 := by
  have hp : 0 < K := by linarith
  have he := resistance_log x y
  have h : |resistance x y/(2*K)+log (1+(R (x-y):ℝ))*(-eta K)| ≤ 1/200 := by
    rw [show resistance x y/(2*K)+log (1+(R (x-y):ℝ))*(-eta K) =
        (resistance x y-log (1+(R (x-y):ℝ))/π)/(2*K) by unfold eta;ring,
      abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*K),div_le_iff₀ (by positivity)]
    linarith
  dsimp only
  rw [gain,rpow_def_of_pos (by positivity),← exp_add]
  constructor
  · exact le_trans (by linarith only [(abs_le.mp h).1]) (add_one_le_exp _)
  refine (exp_le_exp.mpr (abs_le.mp h).2).trans ?_
  exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem power (hK : 1000 ≤ K) (ha : 1/256 < α) (ha' : α ≤ 1/4)
    (hl : 51/100*α ≤ gain K x y*s) (hu : gain K x y*s ≤ 112/100*α) :
    Power K (R (x-y)) s := by
  have hp := gain_power hK x y
  constructor <;> apply le_of_mul_le_mul_left _ (gain_pos K x y) <;>
    linarith only [hp.1,hp.2,hl,hu,ha,ha']

end SpinWave
end Plaquette
