module

public import Plaquette.SwellBalance
public import Plaquette.SwellMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Absolute control of the width-to-variance calibration for the pair winding. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

theorem variance_near (hK : 1344000 ≤ K) :
    998/1000 * K ≤ variance K ∧ variance K ≤ 1002/1000 * K := by
  have hp : 0 < K := by linarith
  have ht := theta_pos hp
  have hu := (PairLimit.weighted_sum hp).hasSum
  have hv : HasSum (single K) (theta K) := (single_sum hp).hasSum
  have hl := hasSum_le (fun j => (corrected_range hp j).1)
    ((hu.mul_left _).sub (hv.mul_left _)) (corrected_sum false hp)
  have hh := hasSum_le (fun j => (corrected_range hp j).2)
    (corrected_sum true hp) ((hu.mul_left _).add (hv.mul_left _))
  rw [variance,le_div_iff₀ ht,div_le_iff₀ ht]
  constructor <;> linarith only [ht,hl,hh,mul_le_mul_of_nonneg_right hK ht.le]

theorem theta_sq (hK : 1344000 ≤ K) : 1 ≤ theta K^2 :=
  one_le_pow₀ (theta_least (by linarith))

theorem response_big (hK : 1344000 ≤ K) : 1 ≤ variance K * theta K^2 :=
  one_le_mul_of_one_le_of_one_le (by linarith [(variance_near hK).1]) (theta_sq hK)

end Horizon
end Plaquette
