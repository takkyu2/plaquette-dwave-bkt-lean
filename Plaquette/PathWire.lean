module

public import Plaquette.WalkWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A seam representative for each integer vector, with unit source at x and sink at y. The case x = y gives the closed sectors. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic

def loopJ (n : ℕ) (i : Bool) := line (0:Site n) i (side n)

theorem loop_out (i : Bool) (f : Face n) : outflow (loopJ n i) f = 0 := by
  have h : side n • step (n:=n) i = 0 := by
    cases i <;> ext <;> simp [step,nsmul_eq_mul]
  rw [loopJ,line_flow,h,add_zero,sub_self]

theorem loop_period (n : ℕ) (i a : Bool) :
    winding a (loopJ n i) = if i = a then 1 else 0 := by
  have h := chart_eq a (loopJ n i)
  rw [loop_out,sub_zero,flux,loopJ,line_count] at h
  by_cases he : i = a
  · rw [ite_eq_left he,div_self (Flux.side_pos n).ne'] at h
    rw [ite_eq_left he,loopJ]; exact_mod_cast h.symm
  rw [ite_eq_right he,zero_div] at h
  rw [ite_eq_right he,loopJ]; exact_mod_cast h.symm

theorem wind_z (j : Current n) (a : Bool) (m : ℤ) :
    winding a (m • j) = m*winding a j := by
  simp only [winding,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem out_z (j : Current n) (m : ℤ) (f : Face n) :
    outflow (m • j) f = (m:ℝ)*outflow j f := by
  simp only [outflow,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_left_comm]

def wire (x y : Site n) (m : Winding) : Current n :=
  rayTo y - rayTo x + m false • loopJ n false + m true • loopJ n true

theorem wire_out (x y : Site n) (m : Winding) (f : Face n) :
    outflow (wire x y m) f = f x - f y := by
  rw [wire,out_add,out_add,out_sub,ray_flow,ray_flow,out_z,out_z,loop_out,loop_out]
  ring

theorem wire_net (x y : Site n) (m : Winding) :
    net (realJ (wire x y m)) = source x y := by
  funext z
  have he := wire_out x y m (dot z)
  rw [out_as_net,dot_eq,← drop_at x y,dotProduct_comm,dot_eq] at he
  exact he

theorem wire_dir (x y : Site n) (m : Winding) : dir (wire x y m) = m := by
  funext a
  simp only [dir,wire,wind_add,wind_sub,wind_z,loop_period,ray_wind]
  cases a <;> simp

def drift (x y : Site n) (m : Winding) (a : Bool) :=
  (m a:ℝ) + (Flux.chart a y - Flux.chart a x)

theorem wire_flux (x y : Site n) (m : Winding) :
    flux (realJ (wire x y m)) = drift x y m := by
  funext a
  rw [chart_eq,wire_out,show winding a (wire x y m) = m a from congrFun (wire_dir x y m) a]
  unfold drift
  ring

end Height
end Plaquette
