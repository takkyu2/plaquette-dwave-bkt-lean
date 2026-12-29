module

public import Plaquette.Oscillation
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed complex neighborhood for the finite-volume response. -/
@[expose] public section
noncomputable section
open Metric
namespace Plaquette
namespace Flux

def radius (p : ℝ) := 1 / (1 + 5*p)

theorem radius_pos {p : ℝ} (hp : 0 ≤ p) : 0 < radius p := by unfold radius; positivity

theorem radius_le {p : ℝ} (hp : 0 ≤ p) : radius p ≤ 1 := by
  rw [radius,div_le_iff₀ (by positivity)]
  linarith

theorem price {p x y : ℝ} (hp : 0 ≤ p) (hx : |x| ≤ radius p) (hy : |y| ≤ radius p) :
    (y^2/2)*p + 4*|x| * p ≤ 1 := by
  have ht := radius_le hp
  have hh : y^2/2 + 4*|x| ≤ 5 * radius p := by
    nlinarith [sq_abs y,abs_nonneg y]
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hh hp).trans ?_
  rw [radius]
  field_simp
  linarith

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (β : ℝ) (i : Bool) {p : ℝ}

theorem periodic (x : ℝ) : realZ c n β i (x+4*Real.pi) = realZ c n β i x := by
  unfold realZ phaseZ twistedTrace
  rw [allTrace_period]

theorem continuous_log : Continuous (fun x => Real.log (realZ c n β i x)) := by
  have h := (phaseZ_holo c n none β i).continuous
  exact (Complex.continuous_re.comp (h.comp Complex.continuous_ofReal)).log
    fun x => (real_pos c n β i x).ne'

theorem log_change (hp : 0 ≤ p) (hc : lowerCurvature (fun x => Real.log (realZ c n β i x)) p)
    (a : ℝ) {t : ℝ} (ht : |t| ≤ 4*Real.pi) :
    |Real.log (realZ c n β i (a+t)) - Real.log (realZ c n β i a)| ≤ 4*|t| * p :=
  variation (continuous_log c n β i) hp (fun x => by rw [periodic]) hc a ht

def tube (p : ℝ) : Prop :=
  ∀ z : ℂ, |z.im| ≤ 4 →
    ‖phaseZ c n none β i z‖ ≤ Real.exp ((z.im^2/2)*p) * (2 * realZ c n β i z.re)

theorem disk (hp : 0 ≤ p) (hc : lowerCurvature (fun x => Real.log (realZ c n β i x)) p)
    (ht : tube c n β i p) (a : ℝ) {z : ℂ} (hz : ‖z-a‖ ≤ radius p) :
    ‖phaseZ c n none β i z‖ ≤ 6 * realZ c n β i a := by
  have hx := (Complex.abs_re_le_norm _).trans hz
  have hy := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_re,Complex.ofReal_re] at hx
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hy
  have hk := radius_le hp
  have hb := (abs_le.mp (log_change c n β i hp hc a
    (hx.trans (by linarith [Real.two_le_pi])))).2
  rw [show a+(z.re-a) = z.re by ring] at hb
  have h₀ := real_pos c n β i a
  have h₁ := real_pos c n β i z.re
  have hd : (z.im^2/2)*p + Real.log (realZ c n β i z.re) ≤ 1 + Real.log (realZ c n β i a) :=
    by linarith [price hp hx hy]
  have he := Real.exp_le_exp.mpr hd
  rw [Real.exp_add,Real.exp_log h₁,Real.exp_add,Real.exp_log h₀] at he
  refine (ht z (by linarith)).trans ?_
  linarith [mul_le_mul_of_nonneg_right (show Real.exp 1 ≤ 3 by
    linarith [Real.exp_one_lt_d9]) h₀.le]

theorem derivatives (hp : 0 ≤ p) (hc : lowerCurvature (fun x => Real.log (realZ c n β i x)) p)
    (ht : tube c n β i p) (a : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (phaseZ c n none β i) a‖ ≤
      (j.factorial : ℝ) * (6 * realZ c n β i a) / radius p ^ j := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (radius_pos hp)
    (phaseZ_holo c n none β i).diffContOnCl
  intro z hz
  rw [mem_sphere,dist_eq_norm] at hz
  exact disk c n β i hp hc ht a hz.le

end Flux
end Plaquette
