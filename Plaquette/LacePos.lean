module

public import Plaquette.LaceAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Jacobi duality gives a uniform positive floor at fixed width, including half a flux quantum. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096

open Harmonic Flux
variable {K L β r s t u ε a : ℝ}

open Jacobi
theorem phase_match (K t : ℝ) (j : ℤ) :
    hot (1/(2*K*Real.pi)) 0 (t/(2*Real.pi)) j =
      Complex.exp ((↑((-((j:ℝ)^2)/(2*K)) : ℝ):ℂ) + ↑((j:ℝ)*t)*Complex.I) := by
  simp only [hot,piece,add_zero]
  have hp := Real.pi_pos
  rw [show -Real.pi * (1/(2*K*Real.pi) * (j:ℝ)^2) = -((j:ℝ)^2)/(2*K) by
    by_cases hk : K = 0
    · simp [hk]
    field_simp,show 2*Real.pi*((j:ℝ)*(t/(2*Real.pi)))=(j:ℝ)*t by field_simp]

theorem dual_curve (hK : 0 < K) (t : ℝ) :
    let a := 1/(2*K*Real.pi)
    let y := t/(2*Real.pi)
    curve K t = (constant a * ∑' j : ℤ, Real.exp (-Real.pi*(((j:ℝ)-y)^2/a)))/theta K := by
  intro a y
  have ha : 0 < a := by unfold a; positivity
  have hh : Summable (hot a 0 y) := by
    refine Summable.of_norm_bounded (single_sum hK) ?_
    intro j
    rw [show hot a 0 y j = _ from phase_match K t j]
    simp only [Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,single,le_refl]
  have hx := congrArg Complex.re (scalar ha 0 y)
  rw [Complex.re_tsum hh,Complex.re_ofReal_mul] at hx
  have hc : (∑' j, cold a 0 y j).re = ∑' j : ℤ, Real.exp (-Real.pi*(((j:ℝ)-y)^2/a)) := by
    rw [← Complex.ofReal_re (∑' j : ℤ, Real.exp (-Real.pi*(((j:ℝ)-y)^2/a))),
      Complex.ofReal_tsum]
    simp only [cold,piece,mul_zero,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_exp]
  rw [hc] at hx
  rw [curve,← hx]
  congr 1
  apply tsum_congr
  intro j
  rw [show hot a 0 y j = _ from phase_match K t j]
  simp only [Complex.exp_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,
    add_zero,zero_add,mul_one,single,mul_comm]

theorem curve_floor (hK : 0 < K) : ∃ d : ℝ, 0 < d ∧ ∀ t, d ≤ curve K t := by
  let a := 1/(2*K*Real.pi)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(constant a * Real.exp (-Real.pi*(1/a))) / theta K,
    div_pos (mul_pos (normalizer ha) (Real.exp_pos _)) (theta_pos hK),fun t => ?_⟩
  rw [dual_curve hK]
  let y := t/(2*Real.pi)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (normalizer ha).le)
    (theta_pos hK).le
  refine le_trans ?_ ((scalar_sum ha y).le_tsum ⌊y⌋ fun _ _ => (Real.exp_pos _).le)
  rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ ha.le) Real.pi_pos.le
  change ((⌊y⌋:ℝ)-y)^2 ≤ 1
  nlinarith [Int.floor_le y,Int.lt_floor_add_one y]

theorem curve_pos (hK : 0 < K) (t : ℝ) : 0 < curve K t := by
  obtain ⟨_,hd,hh⟩ := curve_floor hK
  exact hd.trans_le (hh t)

theorem shift_strict (hK : 0 < K) (hβ : 0 < β) (ht : 0 < t) (hu : t < 2*Real.pi) :
    0 < shift β K t :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr hβ))
    (Real.log_neg (curve_pos hK t) (curve_lt hK ht hu))

end SpinWave
end Plaquette
