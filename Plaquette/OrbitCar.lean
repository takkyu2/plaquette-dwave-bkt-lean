module

public import Plaquette.Port
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! One time slot on a reflection surface. The ordering concerns the channels of the cut. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C]


def anti (X Y : Sq C) := X*Y + Y*X

theorem anti_flip (X Y : Sq C) : anti X Y = anti Y X := add_comm _ _

theorem anti_zero {X Y : Sq C} (h : X*Y = -(Y*X)) : anti X Y = 0 := by
  rw [anti,h,neg_add_cancel]

theorem anti_scale (X Y : Sq C) (r s : ℝ) :
    anti (r • X) (s • Y) = (r*s) • anti X Y := by
  simp only [anti,Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_add,mul_comm s]

theorem anti_sum {ι δ : Type} (x : ι → Sq C) (y : δ → Sq C) (s : Finset ι) (t : Finset δ) :
    anti (∑ i ∈ s, x i) (∑ j ∈ t, y j) = ∑ i ∈ s, ∑ j ∈ t, anti (x i) (y j) := by
  rw [anti,Finset.sum_mul,Finset.mul_sum s x,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]; rfl

variable [DecidableEq C]

theorem parity_create (i : C) :
    parity C * create order i = -(create order i * parity C) := by
  ext s t
  rw [parity,diagonal_mul,Matrix.neg_apply,mul_diagonal,create,of_apply]
  split
  · next h =>
    rw [h.2,card_insert_of_notMem h.1,pow_succ]
    ring
  · simp

theorem parity_down (i : C) :
    parity C * (create order i)ᵀ = -((create order i)ᵀ * parity C) := by
  have hh := congrArg Matrix.transpose (parity_create i)
  rw [transpose_mul,transpose_neg,transpose_mul,parity_T] at hh
  rw [hh,neg_neg]

def takeSlot (f : C → ℝ) : Op C := ∑ i, f i • (create order i)ᵀ

theorem slot_parity (f : C → ℝ) : parity C * takeSlot f = -(takeSlot f * parity C) := by
  simp only [takeSlot,Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    parity_down,smul_neg,Finset.sum_neg_distrib]

theorem slot_same (f h : C → ℝ) : anti (takeSlot f) (takeSlot h) = 0 := by
  rw [takeSlot,takeSlot,anti_sum]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have he := congrArg Matrix.transpose (car_pp order order_injective j i)
  rw [transpose_add,transpose_mul,transpose_mul,transpose_zero] at he
  rw [anti_scale,anti,he,smul_zero]

theorem slot_pair (f h : C → ℝ) :
    anti (takeSlot f) (takeSlot h)ᵀ = (f ⬝ᵥ h) • (1:Op C) := by
  simp only [takeSlot,transpose_sum,transpose_smul,transpose_transpose,anti_sum,anti_scale]
  rw [dotProduct,sum_smul]
  exact sum_congr rfl fun i _ => by simp [anti,car_mp order order_injective]

end Surface
end Plaquette
