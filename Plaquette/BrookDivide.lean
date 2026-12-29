module

public import Plaquette.BrookSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Divide by the central mass after estimating the two errors in absolute value. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Brook
open Filter Topology Metric MeasureTheory Cloud
open scoped Interval
variable {f g v u : ℝ → ℂ} {F G : ℂ → ℂ} {x y z c : ℂ} {k n : ℕ}
  {R M A B S T D C d a b t r h p q l : ℝ}

variable {x₀ y₀ : ℂ} {Z E e : ℝ}

theorem denom (hp : 0 < x₀.re) (he : e ≤ 1/2) (hx : ‖x-x₀‖ ≤ e*x₀.re) :
    0 < ‖x‖ ∧ x₀.re ≤ 2*‖x‖ := by
  have hh := norm_sub_norm_le x₀ x
  rw [norm_sub_rev] at hh
  have hv := mul_le_mul_of_nonneg_right he hp.le
  constructor <;> linarith [Complex.re_le_norm x₀]

theorem divide (hp : 0 < x₀.re) (he : e ≤ 1/2) (ht : 0 ≤ d)
    (hx : ‖x-x₀‖ ≤ e*x₀.re) (hy : ‖y-y₀‖ ≤ e*x₀.re)
    (hb : ‖c‖ ≤ B) (hc : ‖y₀-c*x₀‖ ≤ d*x₀.re) :
    ‖y/x - c‖ ≤ 2*(d+(1+B)*e) := by
  have hp' := denom hp he hx
  have hn : 0 ≤ e := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx) hp
  have hb' := (norm_nonneg _).trans hb
  rw [div_sub' (norm_pos_iff.mp hp'.1),mul_comm x c,norm_div,div_le_iff₀ hp'.1]
  rw [show y - c*x = y₀-c*x₀ + (y-y₀-c*(x-x₀)) by ring]
  refine (norm_add_le ..).trans ((add_le_add hc (norm_sub_le_of_le hy
    (show ‖c*(x-x₀)‖ ≤ B*(e*x₀.re) by rw [norm_mul];gcongr))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hp'.2
    (by positivity : 0 ≤ d+(1+B)*e)]

end Brook
end Plaquette
