module

public import Plaquette.PoleDist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two-sided logarithmic bounds for the source energy at every distance. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem twice_edge (f : Face n) :
    energy f = 2*(f ⬝ᵥ (lap n *ᵥ f)) := by
  rw [dirichlet,energy,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [size_eq,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_bool,gradient,dst,src,ite_true,Bool.false_eq_true,ite_false,tip,along_at]
  ring

theorem energy_translate (f : Face n) (y : Site n) :
    (shift n y *ᵥ f) ⬝ᵥ (lap n *ᵥ (shift n y *ᵥ f)) = f ⬝ᵥ (lap n *ᵥ f) := by
  rw [mulVec_mulVec,(shift_lap _).eq,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,mulVec_mulVec,shift_back,shift_mul,neg_add_cancel]
  have hs : shift n 0 = 1 := by ext; simp [shift,Matrix.one_apply]
  rw [hs,one_mulVec]

theorem rayleigh (x y : Site n) (f : Face n) :
    2*(f x-f y)- f ⬝ᵥ (lap n *ᵥ f) ≤ resistance x y := by
  have he : 0 ≤ (voltage x y-f) ⬝ᵥ (lap n *ᵥ (voltage x y-f)) := by
    rw [dirichlet]; exact sum_nonneg fun _ _ => size_pos _
  have hs : voltage x y ⬝ᵥ (lap n *ᵥ f) = f x-f y := by
    rw [dotProduct_mulVec,← mulVec_transpose,(lap_symm n).eq,charge_solve,drop_at]
  rw [mulVec_sub,charge_solve,sub_dotProduct,dotProduct_sub,dotProduct_sub,hs,
    dotProduct_comm _ (source x y),dotProduct_comm _ (source x y),drop_at x y f] at he
  unfold resistance
  linarith

theorem resistance_lower (x y : Site n) :
    Real.log (1+(R (x-y):ℝ))/8 ≤ resistance x y := by
  let f := shellField (n:=n) (R (x-y)) (1/4)
  have ht := rayleigh x y (shift n (-y) *ᵥ f)
  rw [energy_translate,shift_at,shift_at,add_neg_cancel,← sub_eq_add_neg] at ht
  have he : f (x-y) - f (0:Site n) = (1/4)*harmonicSum (R (x-y)) := shell_height _ _
  have hu : energy f ≤ 8*(1/4)^2 * harmonicSum (R (x-y)) := shell_energy ..
  linarith only [twice_edge f,ht,he,hu,harmonic_log (R (x-y))]

end Height
end Plaquette
