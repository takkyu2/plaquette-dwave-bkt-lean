module

public import Plaquette.PrismMirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Signs of the physical order parameter under the two commuting symmetries. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

theorem odd_form :
    pairD = (1/8 : ℝ) • (F false false * F true true + F true false * F false true) := by
  rw [pair_eq]
  congr 1
  norm_num [pair8,bond,twoUp,Rule.add,Rule.mul,Rule.times,up,cornerSlot,corner,
    raise_eq,tip,sub_mul,mul_sub]
  abel

theorem swap_F (j k b c : Bool) : F j b * F k c = -(F k c * F j b) := by
  simp only [raise_eq,sub_mul,mul_sub]
  have h (v w : Bool) := add_eq_zero_iff_eq_neg.mp
    (car_pp Fin.val Fin.val_injective (slot (tip j v) b) (slot (tip k w) c))
  rw [h,h,h,h]
  abel

def ε (a : Bool) : ℝ := if a then -1 else 1

theorem node_eq (i b) : create Fin.val (slot i b) = node i b := rfl

theorem spin_F (j b : Bool) : spin.push (F j b) = F j (!b) := by
  simp only [spin,raise_eq,map_sub,node_eq,change_node,Equiv.refl_apply]
  cases b <;> rfl

theorem reflect_F (j b : Bool) : reflectA.push (F j b) = ε (!j) • F j b := by
  simp only [reflectA,raise_eq,map_sub,node_eq,change_node,Equiv.refl_apply]
  cases j
  · change node 1 b - node 0 b = (-1:ℝ) • (node 0 b - node 1 b)
    rw [neg_one_smul,neg_sub]
  · change node 2 b - node 3 b = (1:ℝ) • (node 2 b - node 3 b)
    rw [one_smul]

theorem ph_F (j b : Bool) : particleHole.push (F j b) = (F (!j) b)ᵀ := by
  cases j <;> simp [raise_eq,particleHole,convert_up,signs_eq,orbital_slot,tip,
    point0,point1,point2,point3,pole,transpose_sub]

theorem spin_D : spin.push pairD = -pairD := by
  rw [odd_form,map_smul,map_add,map_mul,map_mul,spin_F,spin_F,spin_F,spin_F]
  simp only [Bool.not_false,Bool.not_true]
  rw [swap_F false true true false,swap_F true false true false,← neg_add,add_comm,smul_neg]

theorem reflect_D : reflectA.push pairD = -pairD := by
  rw [odd_form,map_smul,map_add,map_mul,map_mul,reflect_F,reflect_F,reflect_F,reflect_F]
  norm_num [ε]
  module

end Prism

end Seven
end Plaquette
