module

public import Plaquette.PlanarOrder
public import Plaquette.LongClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Macroscopic slow mode in the logarithmic temperature region, in dimension two. -/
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
variable (hd : 0 < d) (hn : 64 + 2*2 ≤ 70)

open Time.Band
namespace Sheet


open Layer

def uniform (d : ℕ) : Board d → ℝ := fun _ => (volume 2 d)⁻¹

theorem mass_uniform (d : ℕ) : Time.mass (uniform d) = 1 := by
  simp only [Time.mass,uniform,abs_of_pos (inv_pos.mpr (volume_pos 2 d)),sum_const,
    card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (volume_pos 2 d).ne'

theorem power_uniform (d : ℕ) : power (uniform d) = (volume 2 d)⁻¹ := by
  simp only [power,uniform,sum_const,card_univ,nsmul_eq_mul]
  have hp := volume_pos 2 d
  change volume 2 d * _ = _
  field_simp

include hd hn in
theorem mean_pair (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hc : effort (d+1) ≤ β*g^2) : 0.0471 ≤ plain g β (uniform d) := by
  have h (i : Board d) := transverse_total hd hn he hg hi (x := 0) (y := i) (.inl le_rfl) hc
  have hh := sum_le_sum (s := univ) fun i _ => h i
  simp only [zero_add,sum_const,nsmul_eq_mul,card_univ] at hh
  rw [sum_comm] at hh
  have hz (z : Board d) : ∑ i, transverseCorr g β z (i+z) = ∑ i, transverseCorr g β z i :=
    Equiv.sum_comp (Equiv.addRight z) (transverseCorr g β z)
  simp only [hz] at hh
  rw [sum_comm] at hh
  unfold transverseCorr at hh
  have hp := volume_pos 2 d
  change volume 2 d * _ ≤ _ at hh
  simp only [plain,uniform,mix,← smul_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,
    Matrix.mul_sum,map_smul,map_sum,smul_eq_mul]
  field_simp
  linarith only [hh]

theorem mean_probe (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hc : effort (d+1) ≤ β*g^2) :
    let X := probes hd hn g (uniform d)
    0.04709 ≤ distribution 2 d 64 g β (X * X) := by
  have heq := (abs_le.mp (exact_prices hd hn hg hi
    (by rw [mass_uniform]; norm_num : Time.mass (uniform d) ≤ 2) β)).2
  rw [probeTime,pair_zero] at heq
  change plain _ _ _ - (network hd hn).avg g β _ ≤ _ at heq
  rw [actual] at heq
  dsimp only
  linarith only [heq,mean_pair hd hn he hg hi hc]

theorem plateau (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (hc : effort (d+1) ≤ β*g^2) (hu : β*g^2 ≤ volume 2 d)
    (h : Train g β N) : 0.029 ≤ responseQ hd hn g β N (uniform d) := by
  have hh := mean_min (generator_sym hd hn g) h.pos hb (probes_tr hd hn g (uniform d))
  rw [show Time.state (generator 2 d 64 g) β = distribution 2 d 64 g β from rfl] at hh
  have hp := (abs_le.mp (response_price hd hn hg.le hi h.many h.fit
    (by rw [mass_uniform]; norm_num : Time.mass (uniform d) ≤ 2))).1
  have hh' := smoothed hd hn hg hi hb (by linarith only [hc,effort_one (d+1)]) (uniform d)
  rw [power_uniform,cost] at hh'
  have hw' : 80*N/6 * (g^2 * (29 * (volume 2 d)⁻¹)) ≤ 0.01727 := by
    have hv := volume_pos 2 d
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h.high (sq_nonneg g),hu,hv]
  linarith only [mean_probe hd hn he hg hi hc,hh,hp,hw',
    mul_le_mul_of_nonneg_left hh' (by positivity : (0:ℝ) ≤ 80*N/6)]

end Sheet

end Crystal
end Plaquette
