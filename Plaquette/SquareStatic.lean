module

public import Plaquette.SlabMean
public import Plaquette.GlobalTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Lower bounds with the duration restriction imposed only on the active slots. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Time Time.Band
namespace Sheet
open Layer
variable (hd : 0 < d) (hn : 64 + 2*2 ≤ 70)

theorem short_mean (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (hc : effort (d+1) ≤ β*g^2) (hu : N*g^2 ≤ volume 2 d/10^12)
    (hN : 10^20 ≤ N) (hβ : 80*N + 4176 ≤ β) : 0.029 ≤ responseQ hd hn g β N (uniform d) := by
  have hh := mean_min (generator_sym hd hn g) (N:=N) (by omega) hb (probes_tr hd hn g (uniform d))
  rw [show Time.state (generator 2 d 64 g) β = distribution 2 d 64 g β from rfl] at hh
  have hp := (abs_le.mp (response_price hd hn hg.le hi hN hβ
    (by rw [mass_uniform]; norm_num : Time.mass (uniform d) ≤ 2))).1
  have hh' := smoothed hd hn hg hi hb (by linarith only [hc,effort_one (d+1)]) (uniform d)
  rw [power_uniform,cost] at hh'
  have hw' : 80*N/6 * (g^2 * (29 * (volume 2 d)⁻¹)) ≤ 0.01727 := by
    have hv := volume_pos 2 d
    field_simp
    linarith only [hu,hv]
  linarith only [mean_probe hd hn he hg hi hc,hh,hp,hw',
    mul_le_mul_of_nonneg_left hh' (by positivity : (0:ℝ) ≤ 80*N/6)]

end Sheet

namespace Layer
variable (hd : 0 < d) (hn : 64 + 2*3 ≤ 70)

theorem short_mean (hl : 2 ≤ d) (he : Even d) (hg : 0 < g)
    (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β) (hc : 1/200 ≤ β*g^2)
    (hu : N*g^2 ≤ volume 3 d/10^12)
    (hN : 10^20 ≤ N) (hβ : 80*N + 4176 ≤ β) :
    0.0289 ≤ responseQ hd hn g β N (meanWeight d) := by
  have hh := mean_min (generator_sym hd hn g) (N := N) (by omega) hb
    (probes_tr hd hn g (meanWeight d))
  rw [show Time.state (generator 3 d 64 g) β = distribution 3 d 64 g β from rfl] at hh
  have hp := (abs_le.mp (response_price hd hn hg.le hi hN hβ
    (by rw [mean_mass]; norm_num : Time.mass (meanWeight d) ≤ 2))).1
  have hw' : 80*N/6*(343*(46.125*g^2)/volume 3 d) ≤ 0.00942 := by
    rw [← mul_div_assoc,div_le_iff₀ (volume_pos 3 d)]
    linarith only [hu,volume_pos 3 d]
  linarith only [global_static hd hn hl he hg hi hb hc,hh,hp,hw',
    mul_le_mul_of_nonneg_left (global_cost hd hn hg hi hb hc)
      (by positivity : (0:ℝ) ≤ 80*N/6)]

end Layer
end Crystal
end Plaquette
