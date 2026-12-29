module

public import Plaquette.WaveGrad
public import Plaquette.SeamSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The static helicity modulus is exactly a signed second moment in electron units. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


theorem tone_sq (m : ℤ) (a : ℝ) :
    tone m * (tone m * (a : ℂ)) = ↑(-((m:ℝ)/2)^2 * a : ℝ) := by
  push_cast
  unfold tone
  calc
    _ = (Complex.I * Complex.I)*((m:ℂ)/2)^2*a := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

theorem Wave.second {F : ℂ → ℂ} {a : ℤ → ℝ}
    (h : Wave F (fun i => a i)) :
    HasSum (fun m : ℤ => -((m:ℝ)/2)^2 * a m) (deriv (deriv F) 0).re := by
  have hd := h.derivative.derivative 0
  simpa only [zero_mul,Complex.exp_zero,one_mul,tone_sq,show ∀ z : ℂ, Complex.reCLM z = z.re from fun _ => rfl,Complex.ofReal_re] using
    (hd.mapL Complex.reCLM)

variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

def proportion (i : Bool) (m : ℤ) := sectorSum (n:=n) c k β i m / Z k (H c n) β

theorem normalized (hk : valid (Mode n P) k) (i : Bool) :
    HasSum (proportion (n:=n) c k β i) 1 := by
  have ht := (sector_sum c k β hk i).div_const (Z k (H c n) β)
  rw [div_self (Z_pos c hk β).ne'] at ht
  exact ht

theorem static_response (hk : valid (Mode n P) k) (i : Bool) :
    HasSum (fun m : ℤ => β⁻¹ * ((m:ℝ)/2)^2 * proportion (n:=n) c k β i m)
      (stiffness c n k β i) := by
  rw [stiffness_eq c n k β i hk]
  refine (((expansion c k β hk i).second.div_const _).mul_left _).congr_fun fun m => ?_
  unfold proportion
  ring

theorem mass_response (hk : valid (Mode n P) k) (hβ : β ≠ 0) (i : Bool) :
    HasSum (fun m : ℤ => ((m:ℝ)/2)^2 * proportion (n:=n) c k β i m)
      (β * stiffness c n k β i) := by
  refine ((static_response c k β hk i).mul_left β).congr_fun fun m => ?_
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hβ,one_mul]

end Harmonic
end Plaquette
