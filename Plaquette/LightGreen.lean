module

public import Plaquette.LightLap
public import Plaquette.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Identify the trace of the regularized inverse walk with a potential pinned at one site. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

abbrev vol (n d : ℕ) := (Fintype.card (Grid n d):ℝ)

theorem vol_pos (n d : ℕ) : 0 < vol n d := by unfold vol;positivity

def pin (x : Grid n d) : ℝ := atomAt 0 x - (vol n d)⁻¹

theorem pin_action (f : Grid n d → ℝ) :
    ∑ x, pin x * f x = f 0 - (vol n d)⁻¹ * ∑ x, f x := by
  simp [pin,sub_mul,sum_sub_distrib,atomAt,ite_mul,mul_sum]

theorem pinned (n d : ℕ) : ∃ f : Grid n d → ℝ, lap f = pin ∧ ∑ x, f x = 0 := by
  apply poisson
  have ht := pin_action (fun _ : Grid n d => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at ht
  rw [ht,show (Fintype.card (Grid n d):ℝ) = vol n d from rfl,
    inv_mul_cancel₀ (vol_pos n d).ne',sub_self]

variable {f : Grid n d → ℝ} (hf : lap f = pin) (hz : ∑ x, f x = 0)
include hf hz
theorem pin_value : dir f f = f 0 := by rw [← lap_apply,hf,pin_action,hz,mul_zero,sub_zero]

variable [NeZero n]
theorem value_mode (k : Grid n d) :
    heat (speed k) = 2*(n:ℝ)*∑ x, C (phase k x) * f x := by
  by_cases hk : k = 0
  · subst k
    simp [speed_origin,heat,hz]
  have he := spectral_pair k false f
  rw [hf,pin_action,wave_charge hk,mul_zero,sub_zero] at he
  simp only [wave,Bool.false_eq_true,ite_false,phase_zero,C_zero,symbolL] at he
  rw [heat]
  exact inv_eq_of_mul_eq_one_right (by linarith only [he])

theorem heat_total : ∑ k : Grid n d, heat (speed k) = 2*(n:ℝ)*vol n d*f 0 := by
  have hv (x : Grid n d) : ∑ k, C (phase k x) = if x = 0 then vol n d else 0 := by
    simp only [phase_symm _ x,sum_C,vol]
  simp only [value_mode hf hz,← mul_sum]
  rw [sum_comm]
  simp [← sum_mul,hv,ite_mul,mul_assoc]


end Light
end Crystal
end Plaquette
