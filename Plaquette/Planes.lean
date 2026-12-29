module

public import Plaquette.PlaneCut
public import Plaquette.Green
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Weights and disjoint cuts for the normalized coordinate sections of a torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


open Flow (length length_pos length_card)
variable (a : Fin n)

def sheetAt (u : Cycle d) : Profile n d :=
  fun x => if x a = u then 1 else 0

def plane (u : Cycle d) : Profile n d := ((length d ^ (n-1))⁻¹) • sheetAt a u
def meanWeight (d : ℕ) : Profile 3 d := fun _ => (length d ^ 3)⁻¹

theorem volume_count (n d : ℕ) : volume n d = length d ^ n := by
  simp only [volume,Grid,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,length_card]

theorem count_slices (d : ℕ) :
    (Fintype.card (Crystal.Slice a d):ℝ) = length d ^ (n-1) := by
  have he := Fintype.card_congr (flat a d)
  have hh := volume_count n d
  rw [volume,he,Fintype.card_prod,Nat.cast_mul,length_card] at hh
  apply mul_left_cancel₀ (length_pos d).ne'
  have hp : 0 < n := by exact Nat.zero_lt_of_lt a.isLt
  rw [hh,← pow_succ',Nat.sub_add_cancel hp]

theorem sum_sheet (u : Cycle d) (f : Profile n d) :
    ∑ x, sheetAt a u x * f x = ∑ t, f (cell a u t) := by
  rw [← Equiv.sum_comp (flat a d).symm,Fintype.sum_prod_type]
  change ∑ z, ∑ t, sheetAt a u (cell a z t) * f (cell a z t) = _
  simp only [sheetAt,cell_ax,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

theorem sum_plane (u : Cycle d) : ∑ x, plane a u x = 1 := by
  have ht := sum_sheet a u (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,card_univ,count_slices] at ht
  simp only [plane,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,ht]
  exact inv_mul_cancel₀ (pow_ne_zero _ (length_pos _).ne')

theorem plane_mass (u : Cycle d) : Time.mass (plane a u) = 1 := by
  refine Eq.trans (sum_congr rfl (fun i _ => abs_of_nonneg ?_)) (sum_plane a u)
  simp only [plane,Pi.smul_apply,smul_eq_mul,sheetAt]
  have hp := length_pos d
  split <;> positivity

theorem plane_average (a : Fin 3) (d : ℕ) :
    (length d)⁻¹ • (∑ u : Cycle d, plane a u) = meanWeight d := by
  funext x
  simp only [plane,sheetAt,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    ← Finset.mul_sum,sum_ite_eq,mem_univ,ite_true,meanWeight]
  simp only [← mul_inv, mul_one]; norm_num; ring

theorem plane_step (b : Cycle d) (i : Fin (d+1)) :
    Opposed a b (plane a (ahead b i)) (plane a (Crystal.back b i)) := by
  have h : Invariant a (fun _ : Grid n d => (length d ^ (n-1))⁻¹) := fun _ _ _ => rfl
  have he (z : Cycle d) : plane a z = stripAt a z (fun _ => (length d ^ (n-1))⁻¹) := by
    funext x; simp [plane,stripAt,sheetAt,mul_ite]
  rw [he,he]; exact h.mirror _ _

theorem side_invariant {c : Fin n} (ha : a ≠ c) (u v : Cycle d) :
    Invariant c (sheetAt a u - sheetAt a v) := by
  intro x y he
  simp only [Pi.sub_apply,sheetAt,he a ha]

theorem three_axes (a : Fin 3) :
    ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ i, i = a ∨ i = b ∨ i = c) := by
  fin_cases a <;> decide
end Layer


end Crystal
end Plaquette
