module

public import Plaquette.HypCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Control consecutive hyperbolic factors without evaluating any alternating infinite sum. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}


theorem sinh_upper (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  let f (t : ℝ) := t * cosh t - sinh t
  have hd (t : ℝ) : HasDerivAt f (t * sinh t) t := by
    convert ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
    ring
  have h : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => by
        have ht' : 0 ≤ t := interior_subset ht
        exact mul_nonneg ht' (sinh_nonneg_iff.mpr ht'))
  simpa [f,sub_nonneg] using h (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) hx hx

theorem cosh_step (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cosh (x+y) ≤ cosh x * exp (x*y + y^2/2) := by
  calc
    _ ≤ cosh x * cosh y + (x*cosh x)*(y*cosh y) := by
      rw [cosh_add]
      exact add_le_add le_rfl (mul_le_mul (sinh_upper hx) (sinh_upper hy)
        (sinh_nonneg_iff.mpr hy) (mul_nonneg hx (cosh_pos _).le))
    _ = cosh x * ((x*y+1) * cosh y) := by ring
    _ ≤ _ := by
      rw [exp_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (add_one_le_exp _) (cosh_le_exp_half_sq _)
        (cosh_pos _).le (exp_pos _).le) (cosh_pos _).le

theorem sinh_step (hx : 0 < x) (hy : 0 < y) :
    (x+y)/sinh (x+y) ≤ x/sinh x := by
  rw [div_le_div_iff₀ (sinh_pos_iff.mpr (add_pos hx hy)) (sinh_pos_iff.mpr hx),sinh_add]
  have hh := le_mul_of_one_le_right (sinh_pos_iff.mpr hx).le (one_le_cosh y)
  have ht := mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr hy.le) (cosh_pos x).le
  linarith only [mul_le_mul_of_nonneg_left hh hx.le,mul_le_mul_of_nonneg_left ht hx.le,
    mul_le_mul_of_nonneg_left (sinh_upper hx.le) hy.le]

end Theta
end Plaquette
