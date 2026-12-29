module

public import Plaquette.WillowCool
public import Plaquette.PlumCrystal
public import Plaquette.WindGate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Half-charge detects the unthreaded face. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror Plaquette.Lattice Surface Surface.Phase
namespace Willow
open Cedar
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I] {A : Sq I}

theorem charge_eq {N : I → ℝ} {a : ℝ} (h : Shift N A a) :
    mismatch (diagonal N) A a = 0 := by
  ext i j
  simp only [mismatch,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,
    smul_eq_mul,Matrix.zero_apply]
  by_cases e : A i j = 0
  · simp [e]
  rw [← h i j e]
  ring

theorem quiet_eq {N : I → ℝ} (h : Shift N A 0) : A * diagonal N = diagonal N * A := by
  have hh := charge_eq h
  rwa [mismatch,zero_smul,add_zero,sub_eq_zero] at hh

theorem clear (N : Sq I) (h : mismatch N A 0 = 0) : A ∈ commutant N := by
  rw [mismatch,zero_smul,add_zero,sub_eq_zero] at h
  exact h

theorem active (i : I) : create order i ∉ commutant (diagonal (numberHalf I)) := by
  intro h
  have he := charge_eq (mode_transfer i false)
  change create order i * diagonal (numberHalf I) = diagonal (numberHalf I) * create order i at h
  simp only [mismatch,modeOp,Bool.false_eq_true,ite_false,h,sub_self,zero_add,electron] at he
  have hx := congrFun (congrFun he {i}) ∅
  norm_num [Matrix.smul_apply,create,signAt] at hx

end Willow
end Plaquette
