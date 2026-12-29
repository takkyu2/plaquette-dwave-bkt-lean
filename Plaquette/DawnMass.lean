module

public import Plaquette.DawnChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Undo a winding translation before summing the two-dimensional Gaussian. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height
set_option synthInstance.maxSize 4096
variable {u v : SpinWave.Point} {κ : ℕ → ℝ} {φ : ℕ → ℕ}

theorem wind_limit (hK : 0 < K) (hk : Tendsto κ atTop (𝓝 K)) (hφ : Tendsto φ atTop atTop)
    (u v : SpinWave.Point) (w : Winding) :
    Tendsto (fun n => wind (κ n) (place (φ n) u) (place (φ n) v) w)
      atTop (𝓝 (shape K (w+(turns v-turns u)))) := by
  rw [← wind_self K (0:Site 0)]
  simp only [wind,Fintype.sum_bool]
  apply Tendsto.rexp
  apply Tendsto.div _ (hk.const_mul _) (by positivity)
  apply Tendsto.neg
  have hh (i : Bool) := ((drift_limit u v w i).comp hφ).pow 2
  simp only [Height.drift,sub_self,add_zero]
  exact (hh true).add (hh false)

theorem mass_limit (hK : 0 < K) (hk : Tendsto κ atTop (𝓝 K)) (hφ : Tendsto φ atTop atTop)
    (u v : SpinWave.Point) :
    Tendsto (fun n => Horizon.mass (κ n) (place (φ n) u) (place (φ n) v))
      atTop (𝓝 (theta K ^ 2)) := by
  have hs : Summable (fun w => shell (twice w)) :=
    (shell_sum (s:=1) (by norm_num)).summable.comp_injective twice_inj
  have he := (Equiv.addRight (turns v-turns u)).tsum_eq (shape K)
  rw [(shape_sum hK).tsum_eq] at he
  rw [← he]
  simp only [Horizon.mass,profile,all_pairs]
  refine tendsto_tsum_of_dominated_convergence (hs.mul_left (ceiling (2*K)))
    (wind_limit hK hk hφ u v) ?_
  filter_upwards [hk.eventually (Ioo_mem_nhds hK (show K < 2*K by linarith))] with n hn w
  rw [Real.norm_eq_abs,abs_of_pos (wind_pos ..)]
  exact envelope hn.1 hn.2.le _ _ _

end Alder
end Plaquette
