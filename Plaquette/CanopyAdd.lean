module

public import Plaquette.CanopyGlobal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Adding sources costs at most twice the sum of their quadratic costs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror Tensor
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]


variable {T : Type} [Fintype T] (c : Bool → T → ℂ)

theorem lap_add (u v : Grid n d → ℝ) : lap (u+v) = lap u + lap v := by
  funext x
  simp only [lap,dir,bondAt,Pi.add_apply,add_sub_add_comm,add_mul,Finset.sum_add_distrib]

theorem lap_real (r : ℝ) (u : Grid n d → ℝ) : lap (r • u) = r • lap u := by
  funext x
  simp only [lap,dir,bondAt,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_assoc,← Finset.mul_sum]

theorem scale_dir (r : ℝ) (u : Grid n d → ℝ) :
    dir (r • u) (r • u) = r^2 * dir u u := by
  simp only [dir,Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun x _ => ?_
  simp only [bondAt,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype T] in
theorem add_value (v w : Part → ℝ) (f h : Field Part n d) :
    value (v+w) (f+h) c = value v f c + value w h c := by
  funext z
  simp only [value,Pi.add_apply,lap_add,Complex.ofReal_add,← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem energy_add (f h : Field B n d) :
    energy (f+h) ≤ 2 * (energy f + energy h) := by
  simp only [energy,dir,← Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
  simp only [bondAt,Pi.add_apply,add_sub_add_comm]
  nlinarith only [sq_nonneg (f i x - f i (step a x) - (h i x - h i (step a x)))]

theorem mass_add {P : ℝ} (hP : 0 ≤ P) (v w : Part → ℝ) :
    mass c P (v+w) ≤ 2 * (mass c P v + mass c P w) := by
  simp only [mass,← Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add,Pi.add_apply,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
    linarith [abs_nonneg (v i),abs_nonneg (w i)])) (by positivity)

end Canopy
end Crystal
end Plaquette
