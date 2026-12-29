module

public import Plaquette.BellStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A uniform upper comparison for the mixed-polarity bond, including its longitudinal term. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


def pole := (via (false,false) (false,false) - via (true,true) (true,true))/2
def summit := (via (false,false) (false,false) + via (true,true) (true,true))/2 -
  via (false,false) (true,true)
def prize := (summit-31.5)/2

theorem pole_cap : |pole| ≤ 42 := by
  rw [abs_le,pole]
  constructor <;> linarith only [via_ss,via_bb,via_nonneg (false,false),via_nonneg (true,true)]

theorem summit_range : 82.5 ≤ summit ∧ summit ≤ 114 := by
  unfold summit
  constructor <;> linarith only [via_oriented,cap_slab 1 (-1)]

theorem prize_nonneg : 0 ≤ prize := by unfold prize; linarith only [summit_range.1]

theorem slab_sharp (s b : ℝ) :
    s^2 * via (false,false) (false,false) + b^2 * via (true,true) (true,true) +
      2*s*b * via (false,false) (true,true) ≤
    31.5*(s^2+b^2) + prize*(s-b)^2 - pole*(b^2-s^2) := by
  have hv : 0 ≤ 31.5 - (via (false,false) (false,false) + via (true,true) (true,true))/2 -
      via (false,false) (true,true) := by
    linarith only [via_ss,via_bb,via_oriented]
  unfold pole prize summit
  linarith only [mul_nonneg hv (sq_nonneg (s+b))]

theorem upper_prize {p q : Bool} (h : p ≠ q) (f : Labels → ℝ) :
    gainPoly (bondGain p q) f ≤
      31.5 * (f ⬝ᵥ f) + prize * (f (false,false) - f (true,true))^2 -
        pole * (f (true,true)^2 - f (false,false)^2) := by
  rw [gain_cross_formula h]
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool]
  linarith only [slab_sharp (f (false,false)) (f (true,true)),
    mul_le_mul_of_nonneg_left (via_sb (by decide : false ≠ true)) (sq_nonneg (f (false,true))),
    mul_le_mul_of_nonneg_left (via_sb (by decide : true ≠ false)) (sq_nonneg (f (true,false))),
    sq_nonneg (f (false,true)),sq_nonneg (f (true,false))]

theorem prize_trial {p q : Bool} (h : p ≠ q) :
    summit/2 ≤ gainPoly (bondGain p q) (alignedPair p q) / 4 := by
  rw [gain_cross_formula h]
  have hp : polarity p * polarity q = -1 := by
    cases p <;> cases q <;> first | contradiction | norm_num [polarity]
  simp only [alignedPair,aligned,ite_true,Bool.false_eq_true,ite_false,hp,one_mul,mul_one]
  have hu (s : Bool) : polarity s ^ 2 = 1 := by cases s <;> norm_num [polarity]
  rw [hu,hu,summit]
  linarith only [via_nonneg (false,true),via_nonneg (true,false)]

end Lattice
end Plaquette
