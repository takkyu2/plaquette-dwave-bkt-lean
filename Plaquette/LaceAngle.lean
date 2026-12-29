module

public import Plaquette.WaveVar
public import Plaquette.ThetaOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The spin-wave partition ratio and the least positive period of its free energy. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096

open Harmonic Flux
variable {K L β r s t u ε a : ℝ}

def curve (K t : ℝ) :=
  (∑' j : ℤ, Real.cos ((j:ℝ)*t) * single K j) / theta K
def shift (β K t : ℝ) := (-β⁻¹) * Real.log (curve K t)

def modulated (K t : ℝ) (j : ℤ) := Real.cos ((j:ℝ)*t) * single K j

theorem angular_bdd (K t : ℝ) (j : ℤ) : |modulated K t j| ≤ single K j := by
  rw [modulated,abs_mul,abs_of_pos (single_pos K j)]
  exact mul_le_of_le_one_left (single_pos _ _).le (Real.abs_cos_le_one _)

theorem angular_sum (hK : 0 < K) (t : ℝ) : Summable (modulated K t) :=
  Summable.of_norm_bounded (single_sum hK) fun j => by
    rw [Real.norm_eq_abs]; exact angular_bdd ..

theorem curve_zero (hK : 0 < K) : curve K 0 = 1 := by
  simpa only [curve,theta,mul_zero,Real.cos_zero,one_mul] using div_self (theta_pos hK).ne'

theorem curve_periodic (K : ℝ) : Function.Periodic (curve K) (2*Real.pi) := by
  intro t
  simp only [curve,mul_add,Real.cos_add_int_mul_two_pi]

theorem angle_strict (ht : 0 < t) (hu : t < 2*Real.pi) : Real.cos t < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one _) ?_
  intro h
  obtain ⟨j,hj⟩ := (Real.cos_eq_one_iff t).mp h
  have hp : 0 < 2*Real.pi := by positivity
  have hx : 0 < (j:ℝ) := pos_of_mul_pos_left (by rwa [hj]) hp.le
  have hy : (j:ℝ) < 1 := (mul_lt_mul_iff_of_pos_right hp).mp (by rwa [hj,one_mul])
  have h₁ : (0:ℤ) < j := by exact_mod_cast hx
  have h₂ : j < (1:ℤ) := by exact_mod_cast hy
  omega

theorem curve_lt (hK : 0 < K) (ht : 0 < t) (hu : t < 2*Real.pi) : curve K t < 1 := by
  apply (div_lt_one (theta_pos hK)).mpr
  refine (angular_sum hK t).tsum_lt_tsum (i:=1)
    (fun j => (le_abs_self _).trans (angular_bdd K t j)) ?_ (single_sum hK)
  simp only [Int.cast_one,one_mul]
  exact mul_lt_of_lt_one_left (single_pos _ _) (angle_strict ht hu)

theorem shift_periodic (β K : ℝ) : Function.Periodic (shift β K) (2*Real.pi) :=
  fun t => by rw [shift,shift,curve_periodic K t]

theorem shift_zero (β : ℝ) (hK : 0 < K) : shift β K 0 = 0 := by
  rw [shift,curve_zero hK,Real.log_one,mul_zero]

end SpinWave
end Plaquette
