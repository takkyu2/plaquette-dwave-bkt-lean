module

public import Plaquette.LumenWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Changing the width in the winding sum costs a vanishing relative error everywhere. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

variable {u v κ Q : ℕ → ℝ} {Y : ℕ → Cell O I B} {φ : ℕ → ℕ}

variable {q s : ℕ → ℝ} {a : ℝ} {X W : (n : ℕ) → Site n}

theorem drift_diff (hK : 0 < K) (hk : Tendsto κ atTop (𝓝 K)) (X W : (n : ℕ) → Site n) :
    Tendsto (fun n => Horizon.mass (κ n) (X n) (W n)-Horizon.mass K (X n) (W n))
      atTop (𝓝 0) := by
  have hs : Summable (fun w => shell (twice w)) :=
    (shell_sum (s:=1) (by norm_num)).summable.comp_injective twice_inj
  have hw (a : ℝ) (ha : 0 < a) (hl : a ≤ 2*K) (n : ℕ) :
      Summable (wind a (X n) (W n)) :=
    Summable.of_nonneg_of_le (fun w => (wind_pos ..).le) (envelope ha hl _ _)
      (hs.mul_left (ceiling (2*K)))
  let r (n : ℕ) (w : Winding) := wind (κ n) (X n) (W n) w - wind K (X n) (W n) w
  have h := hk.eventually (Ioo_mem_nhds hK (show K < 2*K by linarith))
  have ht : Tendsto (fun n => ∑' w, r n w) atTop (𝓝 (∑' _w : Winding, (0:ℝ))) := by
    have hh := hs.mul_left (ceiling (2*K))
    refine tendsto_tsum_of_dominated_convergence (hh.add hh) (summand hK hk X W) ?_
    filter_upwards [h] with n hn w
    rw [Real.norm_eq_abs]
    refine (abs_sub ..).trans ?_
    rw [abs_of_pos (wind_pos ..),abs_of_pos (wind_pos ..)]
    exact add_le_add (envelope hn.1 hn.2.le _ _ _) (envelope hK (by linarith) _ _ _)
  rw [tsum_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h] with n hn
  simp only [Horizon.mass,profile,all_pairs,r]
  exact (hw _ hn.1 hn.2.le n).tsum_sub (hw _ hK (by linarith) n)

theorem shift_ratio (hK : 1344000 ≤ K) (hk : Tendsto κ atTop (𝓝 K))
    (X W : (n : ℕ) → Site n) :
    Tendsto (fun n => Horizon.mass (κ n) (X n) (W n) / Horizon.mass K (X n) (W n))
      atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (drift_diff (by linarith : 0 < K) hk X W).norm.div_const (1/2)
  rw [norm_zero,zero_div] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
  have h := mass_lower hK (X n) (W n)
  have hp : 0 < Horizon.mass K (X n) (W n) := by linarith
  rw [div_sub_one hp.ne',norm_div,Real.norm_eq_abs (Horizon.mass K _ _),abs_of_pos hp]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h

end Lumen
end Plaquette
