module

public import Plaquette.RoseProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Remove the bounded probe after taking the surface mesh limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Filter Topology
open Phase (sn cs size)
variable {I : Type} [Fintype I] {j : I → ℝ} {A B X Y : Sq I}

theorem remove_angle {p r a b : ℝ} (h : ∀ t : ℝ, 0 < t →
    (Real.sin t * p)^2 ≤ r*t^2 * (Real.sin t ^ 2 * b + (1+Real.cos t)^2 * a)) :
    p^2 ≤ 4*r*a := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (1-t^2/6)^2 * p^2 ≤ r * (Real.sin t ^ 2 * b + (1+Real.cos t)^2 * a) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with t ht h1
    change 0 < t at ht
    change t < 1 at h1
    have hs : 0 ≤ t*(1-t^2/6) := mul_nonneg ht.le (by
      linarith only [pow_le_pow_left₀ ht.le h1.le 2])
    have hl : t*(1-t^2/6) ≤ Real.sin t := by linarith only [Real.sin_ge_sub_cube ht.le]
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hl 2) (sq_nonneg p)
    rw [mul_pow,← mul_pow (Real.sin t)] at hb
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    linarith only [hb,h t ht]
  have hh := le_of_tendsto_of_tendsto
    (show Tendsto (fun t : ℝ => (1-t^2/6)^2 * p^2) (𝓝[>] (0:ℝ))
        (𝓝 ((1-(0:ℝ)^2/6)^2 * p^2)) from
      (by fun_prop : Continuous (fun t : ℝ => (1-t^2/6)^2 * p^2)).continuousWithinAt)
    (show Tendsto (fun t : ℝ => r * (Real.sin t ^ 2 * b + (1+Real.cos t)^2 * a))
      (𝓝[>] (0:ℝ)) (𝓝 (r * (Real.sin 0 ^ 2 * b + (1+Real.cos 0)^2 * a))) from
      (by fun_prop : Continuous (fun t : ℝ => r * (Real.sin t ^ 2 * b +
        (1+Real.cos t)^2 * a))).continuousWithinAt) he
  norm_num at hh
  linarith only [hh]

end Rose
end Surface
end Plaquette
