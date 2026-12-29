module

public import Plaquette.LightToll
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite alternating-free square-root approximants with a uniform error up to the spectral endpoints. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

def green (m : ℕ) (x : ℝ) := ∑ i ∈ range m, u i * x^i
def root (m : ℕ) (x : ℝ) := 1 - ∑ i ∈ range m, (u i-u (i+1))*x^(i+1)
def ratio (m : ℕ) (a x : ℝ) := (root m x - a)/√(1-x)

theorem root_step (m : ℕ) (x : ℝ) :
    root (m+1) x = root m x - (u m-u (m+1))*x^(m+1) := by
  rw [root,root,sum_range_succ];ring

theorem green_step (m : ℕ) (x : ℝ) :
    green (m+1) x = green m x + u m*x^m := sum_range_succ _ _

theorem root_eq (m : ℕ) (x : ℝ) :
    root m x = (1-x)*green m x + u m*x^m := by
  induction m with
  | zero => simp [root,green]
  | succ m h => rw [root_step,h,green_step,pow_succ];ring

@[simp] theorem root_zero (m : ℕ) : root m 0 = 1 := by simp [root]
@[simp] theorem root_one (m : ℕ) : root m 1 = u m := by simp [root_eq]

theorem diff_nonneg (i : ℕ) : 0 ≤ u i - u (i+1) := by
  have he := u_rel i
  apply nonneg_of_mul_nonneg_right _ (show 0 < (2:ℝ)*i+2 by positivity)
  linarith only [he,u_pos i]

theorem root_deriv (m : ℕ) (x : ℝ) : HasDerivAt (root m) (-(green m x)/2) x := by
  induction m with
  | zero =>
    rw [show root 0 = fun _ => 1 by funext t; simp [root]]
    simpa [green] using (hasDerivAt_const x (1:ℝ))
  | succ m ih =>
    have he := ((hasDerivAt_id' x).pow (m+1)).const_mul (u m-u (m+1))
    rw [show root (m+1) = fun y => root m y - (u m-u (m+1))*y^(m+1) from funext (root_step m)]
    have hd : -(green (m+1) x)/2 =
        -(green m x)/2 - (u m-u (m+1))*((↑(m+1):ℝ)*x^(m+1-1)*1) := by
      rw [green_step,Nat.add_sub_cancel]
      push_cast
      linarith only [congrArg (fun a => a*x^m) (u_rel m)]
    rw [hd]
    exact ih.sub he

theorem ratio_deriv (m : ℕ) (a : ℝ) {x : ℝ} (h : x < 1) :
    HasDerivAt (ratio m a) ((u m*x^m-a)/(2*√(1-x)^3)) x := by
  have hx := sub_pos.mpr h
  have hp := Real.sqrt_pos.mpr hx
  have he := (((hasDerivAt_id' x).const_sub 1).sqrt hx.ne')
  have hl : (u m*x^m-a)/(2*√(1-x)^3) =
      ((-(green m x)/2)*√(1-x)-(root m x-a)*(-1/(2*√(1-x)))) / √(1-x)^2 := by
    rw [root_eq]
    field_simp
    nlinarith only [congrArg (fun t => green m x*t) (Real.sq_sqrt hx.le)]
  rw [hl]
  exact ((root_deriv m x).sub_const a).div he hp.ne'


end Light
end Crystal
end Plaquette
