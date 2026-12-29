module

public import Plaquette.Hodge
public import Plaquette.TwinFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The full winding measured by the actual electron seam equals harmonic flux plus the source displacement. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic

def realJ (j : Current n) : Flow n := fun a x => j (x,a)

theorem component_sum (j : Current n) (i : Bool) :
    component (realJ j) i =
    ∑ e : Bond n, if e.2 = i then (j e:ℝ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp [component,realJ]

theorem out_as_net (j : Current n) (f : Face n) : outflow j f = f ⬝ᵥ net (realJ j) := by
  rw [← net_adj,edge,outflow,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct]
  exact sum_congr rfl fun x _ => by simp [slope,along_at,realJ,tip]

theorem chart_eq (i : Bool) (j : Current n) :
    flux (realJ j) i = winding i j - outflow j (Flux.chart i) := by
  rw [flux,component_sum,winding,outflow,Int.cast_sum,Finset.sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [Int.cast_mul]
  have hh := Flux.shift i e
  have hp := Flux.side_pos n
  unfold Flux.weight at hh
  split <;> rename_i he
  · rw [ite_eq_left he] at hh
    field_simp at hh ⊢
    linarith only [congrArg (fun t : ℝ => t * (j e:ℝ)) hh]
  rw [ite_eq_right he] at hh
  rw [zero_div]
  linarith only [congrArg (fun t : ℝ => t * (j e:ℝ)) hh]

theorem closed_net {j : Current n} (h : closed j) : net (realJ j) = 0 := by
  funext x
  have he := h (dot x)
  rw [out_as_net,dot_eq] at he
  exact he

theorem charged_net {j : Current n} {x y : Site n} (h : openPair x y j) :
    net (realJ j) = (2:ℝ) • source x y := by
  funext z
  have he := h (dot z)
  rw [out_as_net,dot_eq,← drop_at x y,dotProduct_comm,dot_eq] at he
  exact he

end Height
end Plaquette
