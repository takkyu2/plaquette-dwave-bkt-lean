module

public import Plaquette.LightModes
public import Plaquette.LightMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Fourier averages of arbitrary two-point arrays, including the diagonal contact terms. -/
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

def cost (h : ℝ → ℝ) (t : Mode n d) := h (freq t)/vol n d
def spectral (B : Grid n d → Grid n d → ℝ) (t : Mode n d) :=
  ∑ x, ∑ y, field t x * field t y * B x y
def mass (h : ℝ → ℝ) (Q : Mode n d → ℝ) := ∑ t, cost h t * Q t

theorem kernel_pair (h : ℝ → ℝ) (x y : Grid n d) :
    ∑ t, cost h t * (field t x * field t y) = back h (x-y) := by
  simp only [Fintype.sum_prod_type,cost,freq,field,← mul_sum,wave_pair,back,
    div_mul_eq_mul_div,← sum_div]

theorem trace_formula (h : ℝ → ℝ) (B : Grid n d → Grid n d → ℝ) :
    mass h (spectral B) = ∑ x, ∑ y, back h (x-y)*B x y := by
  simp only [mass,spectral,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul,← kernel_pair]
  simp only [mul_assoc]

theorem spectral_one (B : Grid n d → Grid n d → ℝ) :
    mass (fun _ => 1) (spectral B) = ∑ x, B x x := by
  rw [trace_formula]
  simp [back_one,sub_eq_zero,ite_mul]

theorem contact_bound {h : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hh : ∑ x : Grid n d, |back h x| ≤ 2)
    {B : Grid n d → Grid n d → ℝ} (hb : ∀ x y, |B x y| ≤ p) :
    |mass h (spectral B)| ≤ 2*p*vol n d := by
  have hx (x : Grid n d) : |∑ y, back h (x-y)*B x y| ≤ 2*p := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb x y) (abs_nonneg _)).trans ?_
    rw [← sum_mul,show ∑ y, |back h (x-y)| = ∑ z : Grid n d, |back h z| from
      Equiv.sum_comp (Equiv.subLeft x) (fun z => |back h z|)]
    exact mul_le_mul_of_nonneg_right hh hp
  rw [trace_formula]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hx x).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

variable [NeZero n]

theorem missing_zero (B : Grid n d → Grid n d → ℝ) :
    mass window (spectral B) - mass mask (spectral B) =
      (∑ x, ∑ y, B x y)/vol n d := by
  simp only [trace_formula,back_mask,sub_mul,sum_sub_distrib,← mul_sum,sub_sub_cancel]
  rw [div_eq_inv_mul]

theorem window_point (x y : Grid n d) :
    back window (x-y) =
      ((if y = x then 1 else 0) +
        (∑ a, ((if y = step a x then 1 else 0) + (if y = previous a x then 1 else 0))) /
        (2*(n:ℝ)))/2 := by
  have hu (a : Fin n) : step a (x-y) = step a x - y := by
    ext i; by_cases h : i = a <;> simp [step,h]; abel
  have hv (a : Fin n) : previous a (x-y) = previous a x - y := by
    ext i; by_cases h : i = a <;> simp [previous,h]; abel
  simp only [back_shift,average,hu,hv,sub_eq_zero,eq_comm (a:=x) (b:=y),
    eq_comm (a:=step _ x) (b:=y),eq_comm (a:=previous _ x) (b:=y)]

theorem window_line (B : Grid n d → Grid n d → ℝ) (x : Grid n d) :
    ∑ y, back window (x-y)*B x y =
      (B x x + (∑ a, (B x (step a x) + B x (previous a x)))/(2*n))/2 := by
  simp only [window_point,div_mul_eq_mul_div,add_mul,sum_mul,← sum_div,sum_add_distrib,
    ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun y a =>
      if y = previous a x then B x y else 0)]
  simp

theorem window_formula {B : Grid n d → Grid n d → ℝ} (hs : ∀ x y, B x y = B y x) :
    mass window (spectral B) =
      ((∑ x, B x x) + (∑ a, ∑ x, B x (step a x))/(n:ℝ))/2 := by
  have hh (a : Fin n) : (∑ x, B x (previous a x)) = ∑ x, B x (step a x) := by
    rw [← Equiv.sum_comp (advance a d) (fun x => B x (previous a x))]
    exact sum_congr rfl fun x _ => by
      change B (step a x) (previous a (step a x)) = _
      rw [previous_step,hs]
  rw [trace_formula]
  simp only [window_line,← sum_div,sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun x a => B x (step a x)),
    sum_comm (s:=univ) (t:=univ) (f:=fun x a => B x (previous a x))]
  simp only [hh,← two_mul,mul_div_mul_left _ _ (show (2:ℝ) ≠ 0 by norm_num)]

end Light
end Crystal
end Plaquette
