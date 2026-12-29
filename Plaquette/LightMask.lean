module

public import Plaquette.LightInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Two Fourier masks for contact terms. The estimates hold in the spatial ℓ¹ norm. -/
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

def mask (z : ℝ) := if z = 1 then 0 else window z
def ramp (z : ℝ) := mask z * scale z

theorem mask_unit {z : ℝ} (h : |z| ≤ 1) : 0 ≤ mask z ∧ mask z ≤ 1 := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  unfold mask window
  split <;> constructor <;> linarith only [h1,h2]

theorem ramp_window (z : ℝ) : ramp z = window z * scale z := by
  by_cases h : z = 1
  · simp [h,ramp,scale]
  simp [ramp,mask,h]

theorem strip (z : ℝ) : mask z = window z - (if z = 1 then 1 else 0) := by
  by_cases h : z = 1
  · norm_num [mask,window,h]
  simp [mask,h]

variable [NeZero n]

theorem back_mask (x : Grid n d) : back mask x = back window x - (vol n d)⁻¹ := by
  rw [show mask = (fun z => window z - (if z = 1 then 1 else 0)) from funext strip,back_sub]
  simp only [back,speed_one,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,zero_phase,
    C_zero,one_div]

theorem back_mask_norm : ∑ x : Grid n d, |back mask x| ≤ 2 := by
  simp only [back_mask]
  refine (sum_le_sum fun x _ => abs_sub _ _).trans ?_
  rw [sum_add_distrib,back_window,sum_const,card_univ,nsmul_eq_mul,
    abs_of_pos (inv_pos.mpr (vol_pos n d)),mul_inv_cancel₀ (vol_pos n d).ne']
  norm_num

theorem back_root (m : ℕ) (x : Grid n d) :
    back (fun z => window z * root m z) x ≤ back window x := by
  induction m with
  | zero => simp [root]
  | succ m ih =>
    have he : (fun z => window z * root (m+1) z) =
        (fun z => window z * root m z - (u m - u (m+1)) * (window z*z^(m+1))) :=
      funext fun z => by rw [root_step]; ring
    rw [he,back_sub]
    refine (sub_le_self _ ?_).trans ih
    have ht := mul_nonneg (diff_nonneg m) (back_roll_nn (m+1) x)
    simpa only [back,mul_assoc,← mul_sum,mul_div_assoc] using ht

theorem back_ramp_le (x : Grid n d) : back ramp x ≤ back window x := by
  have h : Tendsto (fun m => back (fun z => window z * root m z) x) atTop (𝓝 (back ramp x)) := by
    simp only [back,ramp_window,scale]
    exact (tendsto_finsetSum _ (fun k _ =>
      (tendsto_const_nhds.mul (root_limit (speed_bound k))).mul tendsto_const_nhds)).div_const _
  exact le_of_tendsto h (Eventually.of_forall fun m => back_root m x)

theorem back_ramp_norm : ∑ x : Grid n d, |back ramp x| ≤ 2 := by
  have he (x : Grid n d) : |back ramp x| ≤ 2*back window x - back ramp x := by
    rw [abs_le]
    constructor <;> linarith only [back_window_nn x,back_ramp_le x]
  refine (sum_le_sum fun x _ => he x).trans ?_
  rw [sum_sub_distrib,← mul_sum,back_total,back_total]
  norm_num [window,ramp,mask]

end Light
end Crystal
end Plaquette
