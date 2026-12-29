module

public import Plaquette.TideSchedule
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Attenuation of the external source and fixed Cauchy radii. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
namespace Tide
open Crystal Crystal.Canopy
open Crystal.Flow (length length_pos)
set_option synthInstance.maxSize 4096
variable {g β u w b V : ℝ} {n d R m : ℕ}

variable {T : Type} [Fintype T] {U : Rose.Pair T} {D : ℝ}

def amplitude : ℝ := 1/10^8
def attenuate (U : Rose.Pair T) : Rose.Pair T := fun b t => amplitude * U b t

theorem attenuate_basic (U : Rose.Pair T) (b : Bool) :
    ∑ t, ‖Rose.tint (attenuate U) b t‖ = amplitude * ∑ t, |U b t| := by
  simp only [Rose.tint,Rose.dye_norm,attenuate,abs_mul,abs_of_pos
    (by norm_num [amplitude] : 0 < amplitude),Finset.mul_sum]

theorem attenuate_price (U : Rose.Pair T) (D : ℝ) :
    Canopy.price (Rose.tint (attenuate U)) D = amplitude^2 * Canopy.price (Rose.tint U) D := by
  simp only [price,Rose.tint,Rose.dye_norm,sq_abs,attenuate,mul_pow,Finset.mul_sum,Finset.sum_mul,mul_assoc]

theorem radii : Real.exp 4 * (1/100)^2 ≤ 1 ∧ 4 * Real.exp 16 * (1/100)^4 ≤ 1 := by
  have h (k : ℕ) : Real.exp k ≤ (2.72:ℝ)^k := by
    simpa using (show Real.exp ((k:ℝ)*1) ≤ (2.72:ℝ)^k by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _)
  have h₁ := h 4
  have h₂ := h 16
  norm_num at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem Budget.energy (h : Budget n d u g β R m w)
    (hp : Canopy.price (Rose.tint U) D * (m*u*g^2) ≤ 1/5000) :
    3*Canopy.price (Rose.tint (attenuate U)) D * (length d / area n d) ≤ ((1/100)*w)^2/2 := by
  rw [attenuate_price,← h.price,amplitude]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg w),sq_nonneg w]

theorem Budget.block (h : Budget n d u g β R m w)
    (hp : Canopy.price (Rose.tint U) D * (m*u*g^2) ≤ 1/5000)
    {P : ℝ} (hc : 0 ≤ P) (hl : ∀ i, P * ∑ t, ‖Rose.tint (attenuate U) i t‖ ≤ (1/100)/2) :
    BlockPrice (attenuate U) P D (1/100) 1 w n d :=
  ⟨⟨by norm_num,hc,h.positive,by linarith only [h.tiny],hl,h.energy hp⟩,
    radii.1,radii.2,zero_le_one⟩

end Tide
end Surface
end Plaquette
