module

public import Plaquette.ResistLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Oriented lattice fields. The positive scalar divergence counts outgoing bonds and the dual difference uses the left minus the right face. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

abbrev Flow (n : ℕ) := Bool → Face n

def edge (J K : Flow n) := ∑ i, (J i ⬝ᵥ K i)
def cost (J : Flow n) := edge J J
def component (J : Flow n) (a : Bool) := ∑ x, J a x

def slope (f : Face n) : Flow n := fun a => -(along n a *ᵥ f)
def net (J : Flow n) : Face n := -∑ a, (along n a)ᵀ *ᵥ J a

def rot (f : Face n) : Flow n := fun a =>
  if a then (along n false)ᵀ *ᵥ f else -((along n true)ᵀ *ᵥ f)
def curl (J : Flow n) : Face n := along n false *ᵥ J true - along n true *ᵥ J false

theorem net_adj (f : Face n) (J : Flow n) : edge (slope f) J = f ⬝ᵥ net J := by
  simp only [edge,slope,net,neg_dotProduct,dotProduct_neg,dotProduct_sum,
    dotProduct_mulVec,vecMul_transpose,sum_neg_distrib]

theorem rot_adj (f : Face n) (J : Flow n) : edge (rot f) J = f ⬝ᵥ curl J := by
  simp only [edge,Fintype.sum_bool,rot,ite_true,Bool.false_eq_true,ite_false,neg_dotProduct,
    mulVec_transpose,← dotProduct_mulVec,curl,dotProduct_add,dotProduct_neg,sub_eq_add_neg]

theorem commute_shift (z w : Site n) : Commute (shift n z) (shift n w) := by
  unfold Commute SemiconjBy
  rw [shift_mul,shift_mul,add_comm z]

theorem commute_steps (n : ℕ) (i j : Bool) : Commute (along n i) (along n j) := by
  unfold along
  exact ((commute_shift ..).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)

theorem commute_back (n : ℕ) (i j : Bool) :
    Commute (along n i) (along n j)ᵀ := by
  rw [along,along,transpose_sub,transpose_one,shift_back]
  exact ((commute_shift ..).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)

theorem curl_slope (f : Face n) : curl (slope f) = 0 := by
  simp only [curl,slope,mulVec_neg,mulVec_mulVec,(commute_steps n false true).eq,sub_self]

theorem net_rot (f : Face n) : net (rot f) = 0 := by
  have hh := congrArg Matrix.transpose (commute_steps n false true).eq
  rw [transpose_mul,transpose_mul] at hh
  simp only [net,rot,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,mulVec_neg,
    mulVec_mulVec,hh,add_neg_cancel,neg_zero]

theorem net_slope (f : Face n) : net (slope f) = lap n *ᵥ f := by
  simp only [net,slope,mulVec_neg,sum_neg_distrib,neg_neg,mulVec_mulVec,lap,sum_mulVec]

theorem curl_rot (f : Face n) : curl (rot f) = lap n *ᵥ f := by
  simp only [curl,rot,ite_true,Bool.false_eq_true,ite_false,mulVec_neg,sub_neg_eq_add,
    mulVec_mulVec,(commute_back n false false).eq,(commute_back n true true).eq,
    lap,Fintype.sum_bool,add_mulVec,add_comm]

theorem lap_decomp (J : Flow n) (a : Bool) :
    lap n *ᵥ J a = slope (net J) a + rot (curl J) a := by
  cases a <;>
    simp only [slope,net,rot,curl,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
      lap,mulVec_neg,mulVec_add,add_mulVec,neg_neg,mulVec_sub,mulVec_mulVec,
      (commute_back n false false).eq,(commute_back n true true).eq,
      (commute_back n true false).eq,(commute_back n false true).eq] <;> abel

end Height
end Plaquette
