module

public import Plaquette.WalkPrice
public import Plaquette.OnePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Dipoles on a periodic plane, resolved up to the shorter of the route and the half side. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Plaquette.Lattice
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


def effort (k : ℕ) := 1 + Real.log ((k:ℝ)+1)

theorem effort_one (k : ℕ) : 1 ≤ effort k := by
  exact le_add_of_nonneg_right (Real.log_nonneg (by simp))

theorem effort_mono (h : j ≤ k) : effort j ≤ effort k :=
  add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))

def Access (x y : Board d) (k : ℕ) := d+1 ≤ k ∨ Route x k y

variable {x y : Board d}

theorem Access.shift (h : Access x y k) (z : Board d) : Access (x+z) (y+z) k :=
  h.imp_right (fun hr => hr.shift _)

theorem pipe_three (X Y Z : Pipes d) :
    action (X+Y+Z) (X+Y+Z) ≤ 3*action X X + 3*action Y Y + 3*action Z Z := by
  simp only [action,inner,Finset.mul_sum,← sum_add_distrib,Pi.add_apply]
  exact sum_le_sum fun a _ => sum_le_sum fun i _ =>
    by linarith only [sq_nonneg (X a i - Y a i),sq_nonneg (X a i - Z a i),sq_nonneg (Y a i - Z a i)]

theorem dipole_cost (h : Access x y k) : Admits (atomAt x - atomAt y) (6*effort k) := by
  have hm : Time.mass (atomAt x - atomAt y) ^ 2 ≤ 10000 * (6*effort k) := by
    have hh : 0 ≤ Time.mass (atomAt x - atomAt y) := sum_nonneg fun _ _ => abs_nonneg _
    linarith only [effort_one k,pow_le_pow_left₀ hh (mass_sub_points x y) 2]
  by_cases hk : k ≤ d
  · obtain ⟨X,hx,hc⟩ := (Or.resolve_left h (by omega)).link hk
    have hu : k ≤ d+1 := by omega
    refine (((cascade_div x hu).chain hx).chain (cascade_div y hu).flip).admits
      ((pipe_three _ _ _).trans ?_) hm
    rw [action_flip,effort]
    linarith only [cascade_log x hu,cascade_log y hu,hc]
  · have hx := cascade_div x (le_refl (d+1))
    rw [pad_last x y] at hx
    have hy := (cascade_div y (le_refl (d+1))).flip
    refine (hx.chain hy).admits ?_ hm
    have hh := pipes_diff (cascade x (d+1)) (cascade y (d+1))
    rw [sub_eq_add_neg] at hh
    have hu := effort_mono (show d+1 ≤ k by omega)
    unfold effort at hu
    unfold effort
    linarith only [hh,cascade_log x (le_refl (d+1)),cascade_log y (le_refl (d+1)),hu,
      show 1 ≤ 1+Real.log ((k:ℝ)+1) from effort_one k]

end Sheet

end Crystal
end Plaquette
