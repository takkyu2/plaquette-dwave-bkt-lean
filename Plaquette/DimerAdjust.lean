module

public import Plaquette.DimerEqual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Local norm and exact field decomposition for the rotated transverse probe. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)


open Time

def adjust (g : ℝ) (x : Grid n d) :=
  A.east x - g • lie A.net.rotation (A.east x)

theorem adjust_sym (g : ℝ) (x : Grid n d) : (A.adjust g x)ᵀ = A.adjust g x := by
  simp only [adjust,lie,transpose_sub,transpose_smul,transpose_mul,A.east_sym,
    A.net.rotation_skew,mul_neg,neg_mul,neg_sub_neg]

theorem east_speed (x : Grid n d) : ‖lie A.net.rotation (A.east x)‖ ≤ 140000 := by
  have ht (i : Bool) : ‖lie A.net.rotation (A.net.east (x,i))‖ ≤ 140000 := by
    have he := (A.net.on_east (x,i)).speed
    rw [card_singleton,Nat.cast_one] at he
    linarith only [he,A.net.east_norm (x,i)]
  rw [east,lie_smul,lie_add,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [plus_cap (ht false) (ht true)]

theorem adjust_error {g : ℝ} (hg : 0 ≤ g) (x : Grid n d) :
    ‖A.adjust g x - A.east x‖ ≤ 140000*g := by
  rw [adjust,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hg,mul_comm]
  exact mul_le_mul_of_nonneg_right (A.east_speed x) hg

theorem adjust_norm {g : ℝ} (hg : 0 ≤ g) (hi : g ≤ 10^(-60:ℤ)) (x : Grid n d) :
    ‖A.adjust g x‖ ≤ 1 := by
  norm_num at hi
  linarith only [hi,A.east_norm x,A.adjust_error hg x,norm_le_norm_sub_add (A.adjust g x) (A.east x)]

theorem pole_mix (v : Grid n d → ℝ) : A.net.pole (flatten v) = mix v A.east := by
  simp only [Fabric.pole,Fabric.patch,Index,Fintype.sum_prod_type,Fintype.sum_bool,mix,east,flatten]
  refine sum_congr rfl fun x _ => ?_
  module

theorem test_mix (g : ℝ) (v : Grid n d → ℝ) :
    mix v (A.adjust g) = A.test g v := by
  simp only [test,Fabric.probe,Fabric.bend,A.pole_mix,mix,adjust,lie_last,lie_smul,
    smul_sub,Finset.smul_sum,sum_sub_distrib,smul_comm (v _) g]

variable (F : A.net.Transfer) [Nonempty κ]

theorem adjust_diag {g : ℝ} (hg : 0 ≤ g) (hi : g ≤ 10^(-60:ℤ)) (β : ℝ) (x : Grid n d) :
    F.avg g β (A.adjust g x * A.adjust g x) ≤ 1 := by
  refine (le_abs_self _).trans (((F.law g β).bound _).trans ?_)
  exact (product_le (A.adjust_norm hg hi x) (A.adjust_norm hg hi x)).trans (by norm_num)

end ArrayData

end Dimer
end Mol
end Plaquette
