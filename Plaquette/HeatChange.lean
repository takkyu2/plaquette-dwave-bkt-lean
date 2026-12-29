module

public import Plaquette.TraceCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A uniform comparison between a heat segment and the segment
with a perturbation removed. The normalization remains fixed. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


open Filter Topology

namespace Estimate
variable [Nonempty κ] {H X Y : Sq κ} {a t : ℝ}

theorem power (h : Estimate H t a X) (n : ℕ) :
    Estimate H (n*t) (a^n) (X^n) := by
  induction n with
  | zero =>
    simpa using (insert H (X := 1) (le_of_eq norm_one))
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.times h

theorem power_err (hy : Estimate H t 1 Y) (h : Estimate H t (a-1) (X-Y)) (n : ℕ) :
    Estimate H (n*t) (a^n-1) (X^n - Y^n) := by
  have hx : Estimate H t a X := by
    simpa only [sub_add_cancel] using h.plus hy
  induction n with
  | zero => simp only [pow_zero,sub_self]; exact zero _ _
  | succ n ih =>
    have he : X^(n+1)-Y^(n+1) = (X^n-Y^n)*X + Y^n*(X-Y) := by
      rw [pow_succ,pow_succ,sub_mul,mul_sub]; abel
    rw [he,Nat.cast_succ,add_mul,one_mul]
    exact ((ih.times hx).plus ((hy.power n).times h)).mono (by rw [one_pow,pow_succ]; linarith)

def replacement (H Y : Sq κ) (t : ℝ) :=
  heat H t * (1 + t • Y)

theorem step_err (H : Sq κ) (ht : 0 ≤ t) (hy : ‖Y‖ ≤ a) :
    Estimate H t (Real.exp (t*a)-1) (replacement H Y t - heat H t) := by
  have he := (free H ht).times ((insert H hy).smul t)
  rw [add_zero,abs_of_nonneg ht,one_mul] at he
  rw [replacement,mul_add,mul_one,add_sub_cancel_left]
  exact he.mono (by linarith only [Real.add_one_le_exp (t*a)])

open scoped Matrix.Norms.Operator in
theorem replacement_limit (H Y : Sq κ) (t : ℝ) :
    Tendsto (fun n => replacement H Y (dt n*t)^n) atTop (𝓝 (heat (H-Y) t)) := by
  apply product_limit (f := fun r => replacement H Y (r*t))
  · have hp : HasDerivAt (fun r => heat H (r*t)) ((-t) • H) 0 := by
      simpa only [heat,smul_smul,mul_neg,zero_mul,neg_zero,zero_smul,exp_zero,one_mul] using!
        hasDerivAt_exp_smul_const ((-t) • H) (0:ℝ)
    have hq : HasDerivAt (fun r => (1 : Sq κ) + (r*t) • Y) (t • Y) 0 := by
      simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const t).smul_const Y).const_add (1:Sq κ)
    simpa [replacement,heat_zero,smul_sub,neg_smul,sub_eq_add_neg] using! hp.fun_mul hq
  · simp [replacement,heat_zero]

theorem change_heat (H : Sq κ) (ht : 0 ≤ t) (hy : ‖Y‖ ≤ a) :
    Estimate H t (Real.exp (t*a)-1) (heat (H-Y) t - heat H t) := by
  have he := replacement_limit H Y t
  apply closed (c := fun _ => Real.exp (t*a)-1) _ tendsto_const_nhds (he.sub_const (heat H t))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hd : 0 ≤ dt n*t := mul_nonneg (by unfold dt; positivity) ht
  have hu := (free H hd).power_err (step_err H hd hy) n
  rwa [heat_pow,← Real.exp_nat_mul,← mul_assoc,dt,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul] at hu

end Estimate

end Time

end Lattice
end Plaquette
