module

public import Plaquette.CanopyMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! From a one-cut cost to a global bound on the generating function. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]


theorem normalize {t r u v w a b c : ℝ} (h : r = (u+v)/2+w)
    (hp : 0 ≤ b) (hq : 0 ≤ c) (he : a^2 ≤ Real.exp (2*t*w) * b * c) :
    a * Real.exp (-(t*r)) ≤ (b * Real.exp (-(t*u)) + c * Real.exp (-(t*v))) / 2 := by
  have hh := mul_le_mul_of_nonneg_right he (sq_nonneg (Real.exp (-(t*r))))
  rw [← mul_pow,sq (Real.exp _),← Real.exp_add] at hh
  have hr : Real.exp (2*t*w) * b * c * Real.exp (-(t*r) + -(t*r)) =
      (b * Real.exp (-(t*u))) * (c * Real.exp (-(t*v))) := by
    calc
      _ = b*c * (Real.exp (2*t*w)*Real.exp (-(t*r) + -(t*r))) := by ring
      _ = b*c * (Real.exp (-(t*u))*Real.exp (-(t*v))) := by
        rw [← Real.exp_add,← Real.exp_add,show 2*t*w+(-(t*r)+ -(t*r)) = -(t*u)+ -(t*v) by
          rw [h]; ring]
      _ = _ := by ring
  rw [hr] at hh
  apply le_of_sq_le_sq _ (by positivity)
  exact hh.trans (by nlinarith only [sq_nonneg (b*Real.exp (-(t*u))-c*Real.exp (-(t*v)))])


theorem dominate (Z : Field B n d → ℂ) {A t : ℝ} (hc : ∀ c : B → ℝ, ‖Z (fun i _ => c i)‖ ≤ A)
    (hf : ∀ f a b, ‖Z f‖^2 ≤ Real.exp (2*t*gap a b f) * ‖Z (copy a b f false)‖ *
      ‖Z (copy a b f true)‖) (f : Field B n d) :
    ‖Z f‖ ≤ A * Real.exp (t*energy f) := by
  rw [← div_le_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
  apply maximum (fun u => ‖Z u‖ * Real.exp (-(t*energy u))) _ _ f
  · intro c
    simpa only [energy_const,mul_zero,neg_zero,Real.exp_zero,mul_one] using
      (show ‖Z (fun i _ => c i)‖ * 1 ≤ A from by simpa using hc c)
  · exact fun u a b => normalize (doubled a b u) (norm_nonneg _) (norm_nonneg _) (hf u a b)

end Canopy
end Crystal
end Plaquette
