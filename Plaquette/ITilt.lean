module

public import Plaquette.IRecur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A tilted Fourier coefficient is controlled by the untilted central coefficient. Add the unused part of the pointwise majorant before projecting. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

variable {F G : ℂ → ℂ} {u v : ℤ → ℝ}

theorem const_four (r : ℝ) : Four (fun _ => (r:ℂ)) (fun j => if j=0 then r else 0) := by
  intro z
  exact (hasSum_ite_eq (0:ℤ) (r:ℂ)).congr_fun fun j => by
    by_cases h : j = 0 <;> simp [h]

theorem Four.majorant (h : Four F u) (g : Four G v) {w : ℝ → ℝ}
    (ha : 0 ≤ a) (hg : ∀ t : ℝ, G (t*Complex.I) = ↑(w t))
    (hw : ∀ t, w t ≤ b) (hf : ∀ t : ℝ, ‖F (t*Complex.I)‖ ≤ a*w t) :
    u 0 ≤ a * v 0 := by
  have hh := h.add (((const_four b).sub g).mul a)
  have he : |u 0 + a * (b-v 0)| ≤ a*b := by
    simpa only [ite_true] using hh.zero (M:=a*b) (fun t => by
      refine le_trans (norm_add_le ..) (le_trans (add_le_add_left (hf t) _) ?_)
      rw [hg,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ha,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hw t))]
      linarith)
  linarith [(abs_le.mp he).2]

theorem wave_real (t : ℝ) : wave (t*Complex.I) = (Real.cos t:ℂ) := by
  rw [Complex.ofReal_cos,Complex.cos,wave]
  simp [neg_mul]

theorem lamp_real (x t : ℝ) :
    lamp x (t*Complex.I) = (Real.exp (x*Real.cos t):ℂ) := by
  rw [lamp,wave_real,Complex.ofReal_exp,Complex.ofReal_mul]

theorem wave_tilt (s t : ℝ) :
    (wave (s+t*Complex.I)).re = Real.cosh s * Real.cos t := by
  rw [wave,Real.cosh_eq]
  simp [Complex.exp_re,Real.cos_neg]
  ring

theorem lamp_bound (hx : 0 ≤ x) (s t : ℝ) (k : ℤ) :
    ‖Complex.exp ((t*Complex.I)*k) * lamp x (s+t*Complex.I)‖ ≤
      Real.exp (x*(Real.cosh s-1)) * Real.exp (x*Real.cos t) := by
  rw [norm_mul,Complex.norm_exp,lamp,Complex.norm_exp,Complex.re_ofReal_mul,wave_tilt]
  rw [show ((t*Complex.I)*k).re = 0 by simp [Complex.mul_re],Real.exp_zero,one_mul,
    ← Real.exp_add,Real.exp_le_exp]
  have h := mul_nonneg hx (mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh s))
    (sub_nonneg.mpr (Real.cos_le_one t)))
  linarith only [h]

theorem tilted (hx : 0 ≤ x) (s : ℝ) (k : ℤ) :
    Real.exp (s*k) * I x k ≤ Real.exp (x*(Real.cosh s-1)) * I x 0 := by
  have he := (((lamp_four x).tilt s).shift (-k)).majorant (lamp_four x) (Real.exp_pos _).le
    (lamp_real x) (b:=Real.exp x) (fun t => Real.exp_le_exp.mpr
      (mul_le_of_le_one_right hx (Real.cos_le_one _))) (fun t => lamp_bound hx s t (-k))
  simpa using he

end Circle
end Plaquette
