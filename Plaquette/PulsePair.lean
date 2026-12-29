module

public import Plaquette.MomentCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A symmetric two-frequency packet supplies a second derivative, up to a remainder of order three. No singular distribution is introduced. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

def pulse (u : Z n) : Packet n :=
  (1/2:ℂ) • (mon (0,u) + mon (0,-u)) - 1

theorem act_pulse (u : Z n) (T : Tagged n → ℂ) :
    act (pulse u) T = (1/2:ℂ)*(T (0,u)+T (0,-u))-T 0 := by
  rw [pulse,act_sub,act_smul,act_add,act_mon,act_mon,act_unit]

theorem pulse_bal (u : Z n) : Balanced (pulse u) := by
  intro T
  simp only [act_pulse,Prod.neg_mk,neg_zero,neg_neg]
  ring

theorem pulse_neg (u : Z n) : pulse (-u) = pulse u := by rw [pulse,pulse,neg_neg,add_comm]

theorem pulse_eval (T : Tagged n → ℂ) (u : Z n) :
    act (pulse u) T - curve (neutralPart T) u =
    (1/2:ℂ)*((neutralPart T u - neutralPart T 0 - lin (neutralPart T) u -
        curve (neutralPart T) u) +
      (neutralPart T (-u) - neutralPart T 0 - lin (neutralPart T) (-u) -
        curve (neutralPart T) (-u))) := by
  have he : lin (neutralPart T) (-u) = -lin (neutralPart T) u := by simp [lin]
  have hh : curve (neutralPart T) (-u) = curve (neutralPart T) u := by
    simp [curve]
  rw [act_pulse,he,hh]
  change _ - _ =
    (1/2:ℂ)*((T (0,u) - T 0 - lin (neutralPart T) u - curve (neutralPart T) u) +
      (T (0,-u) - T 0 - -lin (neutralPart T) u - curve (neutralPart T) u))
  ring


variable {d : ℝ} {U : Z n}

theorem pulse_price (H : Entire (neutralPart T)) (hd : 0 < d)
    (hu : d ≤ 1) (D : InDisk (ray (neutralPart T) U) d⁻¹ M) :
    ‖act (pulse U) T - curve (neutralPart T) U‖ ≤ 8*M*d^3 := by
  have he : ‖(1:ℂ)‖ ≤ d⁻¹ := by rw [norm_one]; exact one_le_inv₀ hd |>.mpr hu
  have h₁ := third_price H hd D (by simpa only [ray_one] using D.2 _ he)
  have D' : InDisk (ray (neutralPart T) (-U)) d⁻¹ M := by
    refine ⟨H.on_ray _,fun t ht => ?_⟩
    simpa only [ray,neg_smul,smul_neg] using D.2 (-t) (by simpa)
  have h₂ := third_price H hd D' (by simpa only [ray_one] using D'.2 _ he)
  rw [pulse_eval,norm_mul,norm_div,norm_one]
  norm_num
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
    (add_le_add h₁ h₂)) (by norm_num)).trans_eq ?_
  ring

theorem pulse_le (H : Entire (neutralPart T)) (hd : 0 < d)
    (hu : d ≤ 1) (D : InDisk (ray (neutralPart T) U) d⁻¹ M) :
    ‖act (pulse U) T‖ ≤ 12*M*d^2 := by
  have hm := (norm_nonneg _).trans (D.origin (inv_pos.mpr hd))
  refine (norm_le_norm_sub_add (act (pulse U) T) _).trans
    ((add_le_add (pulse_price H hd hu D) (curve_price H hd D)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ M*d^2 by positivity)]
end Test
end Plaquette
