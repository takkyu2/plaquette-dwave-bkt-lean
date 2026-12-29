module

public import Plaquette.TraceAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Point evaluation by the two first differences and a single mixed difference. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem trace_line (f : Face n) (y : Coord n) {s : ℕ} (h : s ≤ side n) :
    s*(∑ x, f (x,y)^2) ≤ 2*(f ⬝ᵥ f)+
      2*(s:ℝ)^2*((along n true *ᵥ f) ⬝ᵥ (along n true *ᵥ f)) := by
  have he := sum_le_sum (s:=univ)
    fun x _ => trace_axis (fun z => f (x,z)) y h
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at he
  rw [size_eq,size_eq,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [along_at,step,ite_true,Prod.mk_add_mk,add_zero]
  exact he

theorem trace_site (f : Face n) (o : Site n) {s : ℕ} (h : s ≤ side n) :
    (s:ℝ)^2 * f o ^ 2 ≤
      4*(f ⬝ᵥ f)+4*(s:ℝ)^2*((along n true *ᵥ f) ⬝ᵥ (along n true *ᵥ f))+
      4*(s:ℝ)^2*((along n false *ᵥ f) ⬝ᵥ (along n false *ᵥ f))+
      4*(s:ℝ)^4*((along n true *ᵥ (along n false *ᵥ f)) ⬝ᵥ (along n true *ᵥ (along n false *ᵥ f))) := by
  obtain ⟨x,y⟩ := o
  have hx : s*f (x,y)^2 ≤ 2*(∑ t, f (t,y)^2) +
      2*(s:ℝ)^2*(∑ t, (along n false *ᵥ f) (t,y) ^ 2) := by
    simp only [along_at,step,Bool.false_eq_true,ite_false,Prod.mk_add_mk,add_zero]
    exact trace_axis (fun z => f (z,y)) x h
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) s),
    trace_line f y h, mul_le_mul_of_nonneg_left (trace_line (along n false *ᵥ f) y h)
      (sq_nonneg (s:ℝ))]

end Height
end Plaquette
