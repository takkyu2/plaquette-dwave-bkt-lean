module

public import Plaquette.CanopySeam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Squared cost of the four real fields without mixing cells. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]

variable {T : Type} [Fintype T] {r : T → T} {c : Bool → T → ℂ}
variable (a : Fin n) (b : Cycle d) (v : Part → ℝ) (f : Field Part n d)


def price (c : Bool → T → ℂ) (D : ℝ) :=
  ∑ t, (∑ i : Part, ‖c i.1 t‖ ^ 2) * D ^ 2

theorem price_nonneg (c : Bool → T → ℂ) (D : ℝ) : 0 ≤ price c D := by
  unfold price; positivity

omit [Fintype T] in
theorem cross_price (c : Bool → T → ℂ) (p : Edge a d) (t : T) :
    ‖cross a b f c (p,t)‖^2 ≤
      (∑ i : Part, ‖c i.1 t‖ ^ 2) * (∑ i, jump a b (f i) p ^ 2) := by
  unfold cross
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,mask_norm,Complex.norm_real,Real.norm_eq_abs]
  simpa only [sq_abs] using (sum_mul_sq_le_sq_mul_sq univ (fun i : Part => ‖c i.1 t‖)
    (fun i => |jump a b (f i) p|))

theorem cross_sum (c : Bool → T → ℂ) (D : ℝ) :
    ∑ j, ‖cross a b f c j‖^2 * D^2 ≤ price c D * gap a b f := by
  rw [Fintype.sum_prod_type,price,gap]
  conv_rhs => rhs; rw [sum_comm]
  rw [Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun t _ => (mul_le_mul_of_nonneg_right (cross_price a b f c p t)
    (sq_nonneg D)).trans_eq ?_
  ring

end Canopy
end Crystal
end Plaquette
