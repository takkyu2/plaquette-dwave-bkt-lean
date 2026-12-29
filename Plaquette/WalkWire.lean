module

public import Plaquette.WireHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Construct integer representatives of every sector from open paths and full loops. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic

def stick (e : Bond n) : Current n := Pi.single e 1

theorem stick_at (e : Bond n) (f : Face n) :
    outflow (stick e) f = f e.1 - f (tip e) := by
  simp [stick,outflow,Pi.single_apply]

theorem stick_count (e : Bond n) (a : Bool) :
    component (realJ (stick e)) a = if e.2 = a then 1 else 0 := by
  rw [component_sum]
  rw [Finset.sum_eq_single e]
  · simp [stick]
  · intro k _ hk; simp [stick,hk]
  simp

theorem out_add (j k : Current n) (f : Face n) :
    outflow (j+k) f = outflow j f + outflow k f := by
  simp [outflow,mul_add,sum_add_distrib]

theorem out_sub (j k : Current n) (f : Face n) :
    outflow (j-k) f = outflow j f - outflow k f := by
  simp [outflow,mul_sub,sum_sub_distrib]

theorem wind_add (a : Bool) (j k : Current n) :
    winding a (j+k) = winding a j + winding a k := by
  simp [winding,mul_add,sum_add_distrib]

theorem wind_sub (a : Bool) (j k : Current n) :
    winding a (j-k) = winding a j - winding a k := by
  simp [winding,mul_sub,sum_sub_distrib]

def line (x : Site n) (a : Bool) (k : ℕ) :=
  ∑ i ∈ range k, stick (x+i • step a,a)

theorem line_count (x : Site n) (a : Bool) (k : ℕ) (b : Bool) :
    component (realJ (line x a k)) b = if a = b then (k:ℝ) else 0 := by
  induction k with
  | zero => simp [line,component,realJ]
  | succ k ih =>
    rw [line,sum_range_succ,realJ_add,component_add,stick_count]
    rw [line] at ih
    rw [ih]
    split <;> simp_all

theorem line_flow (x : Site n) (a : Bool) (k : ℕ) (f : Face n) :
    outflow (line x a k) f = f x - f (x+k • step a) := by
  induction k with
  | zero => simp [line,outflow]
  | succ k ih =>
    rw [line,sum_range_succ,out_add,stick_at]
    rw [line] at ih
    rw [ih,tip,add_smul,one_smul,← add_assoc]
    ring

def rayTo (x : Site n) : Current n :=
  line 0 false x.1.val + line (x.1.val • step false) true x.2.val

theorem ray_flow (x : Site n) (f : Face n) : outflow (rayTo x) f = f 0 - f x := by
  rw [rayTo,out_add,line_flow,line_flow,zero_add,← coord_path x]
  ring

theorem ray_count (x : Site n) (a : Bool) :
    component (realJ (rayTo x)) a = (coord a x).val := by
  rw [rayTo,realJ_add,component_add,line_count,line_count]
  cases a <;> simp [coord]

theorem ray_wind (x : Site n) (a : Bool) : winding a (rayTo x) = 0 := by
  have ht := chart_eq a (rayTo x)
  rw [ray_flow,flux,ray_count,Flux.chart,Flux.chart] at ht
  have h : coord (n:=n) a 0 = 0 := by cases a <;> rfl
  rw [h,ZMod.val_zero,Nat.cast_zero,zero_div] at ht
  exact_mod_cast (show (winding a (rayTo x):ℝ) = 0 by linarith)

end Height
end Plaquette
