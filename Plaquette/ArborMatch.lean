module

public import Plaquette.ArborDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Thermodynamic comparison of complete zero-winding pressures through a common patch. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

def pressure (a : ℝ) (F : Errors n) := Real.log (bulk a F) / (side n:ℝ)^2

theorem Costed.lim (hf : Costed a F) (ha : Big a) :
    Tendsto (pressureN F) atTop (𝓝 (pressure a F)) :=
  ((bulk_limit ha hf.2.1).log (hf.bulk_pos ha).ne').div_const _

theorem match_pressure {d m : ℕ} {G : Errors d} {J : Errors m}
    (hf : Costed a F) (hj : Costed a J) (ha : Big a)
    (hc : Consistent G F) (hk : Consistent G J)
    (hd : 8404 ≤ d) (hl : 2*d^2 < side n) (hm : 2*d^2 < side m) :
    |pressure a F - pressure a J| ≤ 67232*rentSum a/d := by
  apply le_of_tendsto ((hf.lim ha).sub (hj.lim ha)).abs
  filter_upwards [bright ha] with N hn
  refine (abs_sub_le _ (patchN G N) _).trans ?_
  rw [abs_sub_comm (patchN G N)]
  exact (add_le_add (hc.match_log hf ha hn hd hl) (hk.match_log hj ha hn hd hm)).trans_eq (by ring)


end Arbor
end Plaquette
