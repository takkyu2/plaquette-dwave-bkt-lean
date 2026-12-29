module

public import Plaquette.IBend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform, quantitative first-moment asymptotic. Two low-order recurrences control the entire fourth-order error. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

theorem low_one (x : ℝ) : x*(I x 0 - I x 2) = 2*I x 1 := by
  have h := recur x 1
  norm_num at h;linarith

theorem low_two (x : ℝ) : x*(I x 1 - I x 3) = 4*I x 2 := by
  have h := recur x 2
  norm_num at h;linarith

theorem bend_identity (x : ℝ) :
    x*(bend x 0 + average (bend x) 0) = I x 1 - I x 2 := by
  norm_num [bend,average,symmetric]
  linarith only [low_one x,low_two x]

theorem bend_two (x : ℝ) :
    x^2 * bend x 0 = 2*x^2*(I x 0-I x 1) - x * I x 1 := by
  norm_num [bend,average,symmetric]
  linarith only [congrArg (fun z => x*z) (low_one x)]

theorem bend_bound (hx : 0 ≤ x) : x^2 * bend x 0 ≤ 18 * I x 0 := by
  have he : I x 1 ≤ I x 0 := by simpa using tilted hx 0 1
  have hh := congrArg (fun z => x*z) (bend_identity x)
  linarith only [hh,mul_le_mul_of_nonneg_left he hx,low_one x,he,center_sq hx,
    mul_le_mul_of_nonneg_left (bend_lower hx) (sq_nonneg x)]

theorem first_bound (hx : 1 ≤ x) :
    |x^2 * (1-ratio x 1) - x/2| ≤ 10 := by
  have hp : 0 ≤ x := by linarith
  have hz := center_pos hp
  have h₁ := mul_nonneg (sq_nonneg x) (bend_positive hp)
  have h₂ := bend_bound hp
  rw [bend_two] at h₁ h₂
  have he := ratio_le hp 1
  have hh : 0 ≤ 2*x^2*(1-ratio x 1)-x*ratio x 1 ∧
      2*x^2*(1-ratio x 1)-x*ratio x 1 ≤ 18 := by
    unfold ratio
    constructor <;> field_simp <;> linarith
  have hl : x*(1-ratio x 1) ≤ 10 := by
    apply le_of_mul_le_mul_left _ (show 0 < x by linarith)
    linarith [mul_le_mul_of_nonneg_left he hp]
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left he hp]

end Circle
end Plaquette
