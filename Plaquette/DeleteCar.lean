module

public import Plaquette.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The CAR for linear combinations across an arbitrary list of time slots. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]


variable {D : Type} [Fintype D] [DecidableEq D]

def blend (P : Sq D) (x : Sq C) (y : Sq D) := x ⊗ₖ P + (1:Sq C) ⊗ₖ y

omit [Fintype C] [Fintype D] [DecidableEq D] in
theorem blend_tr (P : Sq D) (h : Pᵀ = P) (x : Sq C) (y : Sq D) :
    (blend P x y)ᵀ = blend P xᵀ yᵀ := by
  have e (A : Sq C) (B : Sq D) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
  rw [blend,blend,transpose_add,e,e,h,transpose_one]

theorem blend_anti {P : Sq D} {x u : Sq C} {y v : Sq D} (h : P*P = 1)
    (hy : P*y = -(y*P)) (hv : P*v = -(v*P)) :
    anti (blend P x y) (blend P u v) =
      anti x u ⊗ₖ (1:Sq D) + (1:Sq C) ⊗ₖ anti y v := by
  simp only [blend,anti,add_mul,mul_add,← mul_kronecker_mul,h,hy,hv,one_mul,mul_one,
    kronecker_neg,kronecker_add,add_kronecker]
  abel

theorem remove_tr_parity (f : α → C → ℝ) (l : List α) :
    parityList C l * (remove f l)ᵀ = -((remove f l)ᵀ * parityList C l) := by
  have hh := congrArg Matrix.transpose (remove_parity f l)
  rw [transpose_mul,transpose_neg,transpose_mul,parityList_T] at hh
  rw [hh,neg_neg]

theorem remove_cons (f : α → C → ℝ) (u : α) (l : List α) :
    remove f (u::l) = blend (parityList C l) (takeSlot (f u)) (remove f l) := by
  rw [remove]; rfl

theorem remove_same (f h : α → C → ℝ) (l : List α) :
    anti (remove f l) (remove h l) = 0 := by
  induction l with
  | nil => simp [anti,remove]
  | cons u l ih =>
    rw [remove_cons,remove_cons,blend_anti (parityList_sq _) (remove_parity f l)
      (remove_parity h l),slot_same,ih,zero_kronecker,kronecker_zero,zero_add]

theorem remove_pair (f h : α → C → ℝ) (l : List α) :
    anti (remove f l) (remove h l)ᵀ = metric l f h • (1:Sq (Paths C l)) := by
  induction l with
  | nil => simp [anti,remove,metric]
  | cons u l ih =>
    rw [remove_cons,remove_cons,blend_tr _ (parityList_T _),
      blend_anti (parityList_sq _) (remove_parity f l) (remove_tr_parity h l),
      slot_pair,ih,smul_kronecker,kronecker_smul,one_kronecker_one,← add_smul]
    simp [metric]

end Surface
end Plaquette
