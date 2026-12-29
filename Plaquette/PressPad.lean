module

public import Plaquette.PadMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! The trial-flow principle for arbitrary planar charges and its application to a pair of nested squares. -/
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


variable {w v : Signal d} {X Y : Pipes d} {e : ℝ}

theorem Current.zero_sum (h : Current w X) : ∑ z, w z = 0 := by
  have he := h (fun _ => 1)
  simpa only [action,inner,grad,sub_self,mul_zero,mul_one,sum_const_zero] using he.symm

theorem Current.diff (h : Current w X) (g : Current v Y) : Current (w-v) (X-Y) := by
  intro f
  have h₁ := h f
  have h₂ := g f
  simp only [action,inner,Pi.sub_apply,sub_mul,sum_sub_distrib] at h₁ h₂ ⊢
  rw [h₁,h₂]

theorem Current.admits (h : Current w X) (he : action X X ≤ e)
    (hw : Time.mass w ^ 2 ≤ 10000*e) : Admits w e := by
  obtain ⟨f,hf,_⟩ := poisson h.zero_sum
  refine ⟨⟨f,hf,?_⟩,hw⟩
  have hl : action X (grad f) = dir f f := by rw [h f,inner,← hf,lap_apply]
  have hh : 2*action X (grad f) ≤ action X X + action (grad f) (grad f) := by
    simp only [action,inner,Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun a _ => sum_le_sum fun i _ => by nlinarith [sq_nonneg (X a i - grad f a i)]
  rw [hl,show action (grad f) (grad f) = dir f f from rfl] at hh
  linarith only [he,hh]

theorem pipes_diff (X Y : Pipes d) : action (X-Y) (X-Y) ≤ 2*action X X + 2*action Y Y := by
  simp only [action,inner,Finset.mul_sum,← sum_add_distrib,Pi.sub_apply]
  exact sum_le_sum fun a _ => sum_le_sum fun i _ => by nlinarith [sq_nonneg (X a i + Y a i)]

theorem admit_step (x y : Board d) (hk : k ≤ d) :
    Admits (splitPad x y k - splitPad x y (k+1)) (4*expenditure d k) := by
  have hh : Current (splitPad x y k - splitPad x y (k+1)) (fans x k - fans y k) := by
    rw [switcher]; exact (staged x hk).diff (staged y hk)
  exact hh.admits ((pipes_diff _ _).trans (by linarith only [fan_power x hk,fan_power y hk]))
    (shift_mass x y hk)

end Sheet

end Crystal
end Plaquette
