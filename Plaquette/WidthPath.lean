module

public import Plaquette.WidthCost
public import Plaquette.IntegerGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The physical Gaussian is fixed throughout the interpolation. Approximation is uniform over the entire interval. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}

variable {f g F G : ℤ → ℝ} {S : Set ℝ} {A B : ℝ → ℤ → ℝ} {z : ℝ}


namespace Width
variable (ha : Big a)
include ha

theorem aux (hx : x ∈ interval a) : 0 < target a - x := (low_pos ha).trans_le (limits ha hx).1

theorem root_cont : ContinuousOn (root a) (interval a) :=
  Real.continuous_sqrt.comp_continuousOn (continuousOn_const.div
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
    (fun _ hx => mul_ne_zero (by norm_num) (aux ha hx).ne'))

theorem coeff_cont (n : ℕ) (k : ℤ) :
    ContinuousOn (fun x => coeff a n x k) (interval a) := by
  apply walk_cont _ _ (continuousOn_id.neg.div_const _)
  exact fun _ hx _ hi => (low_pos ha).trans_le (grid_low (start ha) (limits ha hx).1 n _ hi)

theorem left (hy : y ∈ Set.Icc (1/2:ℝ) 1) (n : ℕ) :
    phase a ≤ Seed.slopeSum (root a (-change a)) y (band (size n)) (coeff a n (-change a)) := by
  simpa only [one_mul] using gain ha (x:= -change a) (z:=1) ⟨le_rfl,order ha⟩
    (by simp) (by simp [abs_of_pos (change_pos ha)]) hy n

theorem right (hy : y ∈ Set.Icc (1/2:ℝ) 1) (n : ℕ) :
    Seed.slopeSum (root a (change a)) y (band (size n)) (coeff a n (change a)) ≤ -phase a := by
  have hh := gain ha (x:=change a) (z:= -1) ⟨order ha,le_rfl⟩
    (by simp) (by simp [abs_of_pos (change_pos ha)]) hy n
  linarith

theorem as_bell (hx : x ∈ interval a) :
    PairLimit.single ((root a x)^2) = bell (target a + -x) := by
  funext k
  rw [PairLimit.single,bell,square ha hx]
  congr 1
  have := aux ha hx
  rw [← sub_eq_add_neg]
  field_simp

theorem approximate (hx : x ∈ interval a) (n : ℕ) (k : ℤ) :
    |bell (target a) k - con (size n) (lift (coeff a n x))
      (PairLimit.single ((root a x)^2)) k| ≤ fault (low a) (change a) n := by
  rw [as_bell ha hx]
  exact ratio_error (low_pos ha) (low_small ha) (start ha) (limits ha hx).1
    (by rw [abs_neg];exact abs_le.mpr hx) n k

theorem uniform : Tendsto (fault (low a) (change a)) atTop (𝓝 0) :=
  fault_limit (low_pos ha) _

end Width

end Theta
end Plaquette
