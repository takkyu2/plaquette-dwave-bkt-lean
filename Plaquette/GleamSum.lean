module

public import Plaquette.GleamAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! A kinetic-energy upper bound for the electronic response. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Gleam
open Matrix Tensor Mirror NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {g β a t C : ℝ} {K J : Sq ι}

theorem logarithm (hh : K.IsSymm) (J : Sq ι) (a β t : ℝ) :
    Real.log (exp (doubled K J a β t)).trace =
      Real.log 2 + Real.log (circular K J a β t).re := by
  rw [twice,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (positive hh J a β t).ne']

theorem compare (hh : K.IsSymm) (hb : 0 < β) (J : Sq ι) (a t : ℝ) :
    equilibrium β (circular K J a β) t + equilibrium β (circular K J a β) (-t) -
      2 * equilibrium β (circular K J a β) 0 ≤
        (2-2*Real.cos (t*a)) * Gibbs.avg (β • total K J) (J + Jᵀ) := by
  have h := Flux.log_mid (symmetric hh J a β 0) (symmetric hh J a β t)
    (symmetric hh J a β (-t))
  rw [difference,logarithm hh,logarithm hh,logarithm hh,map_smul,smul_eq_mul,initial,avg_double] at h
  unfold equilibrium
  apply le_of_mul_le_mul_left _ hb
  field_simp
  linarith only [h]

theorem ceiling (hh : K.IsSymm) (hb : 0 < β) (hc : 0 ≤ C)
    (hm : Gibbs.avg (β • total K J) (J + Jᵀ) ≤ C) (a : ℝ) :
    Mirror.response β (circular K J a β) ≤ C * a^2 := by
  apply curvature (smooth hh J a β) (by positivity)
  intro t
  refine (compare hh hb J a t).trans ?_
  have hn : 0 ≤ 2-2*Real.cos (t*a) := by linarith only [Real.cos_le_one (t*a)]
  have hw := (le_abs_self _).trans (Flux.cos_loss2 (t*a))
  exact (mul_le_mul_of_nonneg_left hm hn).trans
    (by linarith only [mul_le_mul_of_nonneg_right hw hc])

end Gleam
end Plaquette
