module

public import Plaquette.LightGreen
public import Plaquette.LogAccess
public import Plaquette.EnergyFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Use explicit test currents to estimate the trace of the inverse walk in two and three dimensions. -/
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

theorem dir_pair (f h : Grid n d → ℝ) :
    2*dir f h ≤ dir f f + dir h h := by
  simp only [dir,mul_sum,← sum_add_distrib,bondAt]
  exact sum_le_sum fun a _ => sum_le_sum fun x _ => by
    linarith only [sq_nonneg ((f x-f (step a x))-(h x-h (step a x)))]

theorem dipole_pair (x y : Grid 2 d) (f : Grid 2 d → ℝ) :
    2*(f x - f y) ≤ dir f f + 6*Sheet.effort (d+1) := by
  obtain ⟨h,ha,hh⟩ := (Sheet.dipole_cost
    (x:=x) (y:=y) (k:=d+1) (Or.inl le_rfl)).1
  have he : dir f h = f x - f y := by
    rw [dir_symm,← lap_apply,ha]
    simp [atomAt,sub_mul,sum_sub_distrib,ite_mul]
  rw [← he]
  exact (dir_pair f h).trans (add_le_add le_rfl hh)

theorem plane_heat (d : ℕ) :
    ∑ k : Grid 2 d, heat (speed k) ≤ vol 2 d * (24*Sheet.effort (d+1)) := by
  obtain ⟨f,hf,hz⟩ := pinned 2 d
  have he := sum_le_sum (s:=univ) fun y _ => dipole_pair 0 y f
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hz,sub_zero,
    pin_value hf hz] at he
  rw [heat_total hf hz]
  unfold vol
  norm_num only
  linarith only [he]

theorem cube_heat (hd : 2 ≤ d) :
    ∑ k : Grid 3 d, heat (speed k) ≤ vol 3 d * 1.695 := by
  obtain ⟨f,hf,hz⟩ := pinned 3 d
  have he := Flow.price_potential 0 hd f (-1)
  rw [Flow.expectation,hz,zero_div,sub_zero,pin_value hf hz] at he
  have hl : f 0 ≤ 0.2825 := by linarith only [he]
  rw [heat_total hf hz]
  norm_num only
  linarith only [mul_le_mul_of_nonneg_left hl (vol_pos 3 d).le]

def tempCost (n d : ℕ) := if n = 2 then 24*Sheet.effort (d+1) else 1.695

theorem temp_bound (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 2 ≤ d) :
    ∑ k : Grid n d, heat (speed k) ≤ vol n d * tempCost n d := by
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · exact plane_heat d
  exact cube_heat hd

theorem temp_high (n d : ℕ) : tempCost n d ≤ 24*Sheet.effort (d+1) := by
  unfold tempCost
  split
  · exact le_rfl
  · linarith only [Sheet.effort_one (d+1)]


end Light
end Crystal
end Plaquette
