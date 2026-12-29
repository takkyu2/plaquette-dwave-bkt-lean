module

public import Plaquette.GlobalBase
public import Plaquette.BandCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Uniform-in-volume persistence of the zero mode throughout a fixed fraction of the time circle. -/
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


open Time
variable (hd : 0 < d) (hn : 64 + 2*3 ≤ 70)


namespace Layer

theorem global_cost (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) :
    distribution 3 d 64 g β (double (generator 3 d 64 g) (probes hd hn g (meanWeight d))) ≤
      343*(46.125 * g^2) / volume 3 d := by
  have hq : ∀ x, distribution 3 d 64 g β (double (generator 3 d 64 g) (localTest hd hn g x))
        ≤ 46.125 * g^2 := by
    intro x
    have hs : transverseCorr g β x x ≤ 1/2 * (1/2) :=
      (le_abs_self _).trans (((distribution_law hd hn g β).bound _).trans
        (product_le (moment_norm x) (moment_norm x)))
    exact (test_price hd hn hg hi hb hc x).trans
      (by linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg g)])
  have hv : Flow.length d ^ 3 = (Fintype.card (Grid 3 d):ℝ) := (Flow.count_cube d).symm
  simp only [probes,Time.mix,meanWeight,← smul_sum,hv]
  exact mean_band (generator_sym hd hn g) hb _ (localTest_tr hd hn g)
    (by positivity) hq contacts contact_count (fun _ _ h => distant hd hn g h)

theorem global_time (hl : 2 ≤ d) (he : Even d) (hg : 0 < g)
    (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β) (hc : 1/200 ≤ β*g^2)
    (hu : β*g^2 ≤ 0.001*volume 3 d)
    (hN : 10^20 ≤ N) (hβ : 80*N + 4176 ≤ β) (hw : 80*N ≤ β/280) :
    0.0289 ≤ responseQ hd hn g β N (meanWeight d) := by
  have hh := mean_min (generator_sym hd hn g) (N := N) (by omega) hb
    (probes_tr hd hn g (meanWeight d))
  rw [show Time.state (generator 3 d 64 g) β = distribution 3 d 64 g β from rfl] at hh
  have hp := (abs_le.mp (response_price hd hn hg.le hi hN hβ
    (by rw [mean_mass]; norm_num : Time.mass (meanWeight d) ≤ 2))).1
  have hw' : 80*N/6*(343*(46.125*g^2)/volume 3 d) ≤ 0.00942 := by
    rw [← mul_div_assoc,div_le_iff₀ (volume_pos 3 d)]
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg g),hu,volume_pos 3 d]
  linarith only [global_static hd hn hl he hg hi hb hc,hh,hp,hw',
    mul_le_mul_of_nonneg_left (global_cost hd hn hg hi hb hc)
      (by positivity : (0:ℝ) ≤ 80*N/6)]

theorem plane_ceiling (hd : 0 < d) (hn : 64+2*n ≤ 70) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hN : 10^20 ≤ N) (hβ : 80*N + 4176 ≤ β) (a : Fin n) (u : Cycle d) :
    responseQ hd hn g β N (plane a u) ≤ 0.252 := by
  have hp := (abs_le.mp (response_price hd hn hg.le hi hN hβ
    (by rw [plane_mass]; norm_num : Time.mass (plane a u) ≤ 2))).2
  have ht := mean_max (β := β) (generator_sym hd hn g) (N := N) (by omega) (by linarith only [hβ])
    (probes_tr hd hn g (plane a u))
  rw [show Time.state (generator n d 64 g) β = distribution n d 64 g β from rfl] at ht
  have hx : ‖probes hd hn g (plane a u)‖ ≤ 0.501 :=
    (mix_cap _ (test_cap hd hn hg.le hi)).trans (by rw [plane_mass,one_mul])
  linarith only [ht.trans ((le_abs_self _).trans (((distribution_law hd hn g β).bound _).trans
    (product_le hx hx))),hp]

end Layer

end Crystal
end Plaquette
