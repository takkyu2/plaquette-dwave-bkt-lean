module

public import Plaquette.DGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Uniqueness and the exact nearest-neighbour potential drop. Translation and sign reversal are derived with no basis conventions. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

def pole (y : Site n) := inverseL n *ᵥ dot y

theorem single_drop (x y : Site n) :
    (lap n *ᵥ pole y) x = (if x = y then 1 else 0) - 1/vol n := by
  rw [pole,green_solve]
  simp [flat,average,dot,Pi.single_apply]

theorem unique_pole {f : Face n} (y : Site n) (hf : ∑ x, f x = 0)
    (he : ∀ x, (lap n *ᵥ f) x = (if x = y then 1 else 0) - 1/vol n) : f = pole y := by
  apply sub_eq_zero.mp
  apply kernel_zero
  · simp only [Pi.sub_apply,sum_sub_distrib,hf,pole,green_center,sub_zero]
  rw [mulVec_sub,sub_eq_zero]
  exact funext fun x => (he x).trans (single_drop _ _).symm

theorem relocate (x y : Site n) : pole y x = pole 0 (x-y) := by
  have hh : shift n (-y) *ᵥ pole 0 = pole y := by
    apply unique_pole
    · simp only [shift_at]
      exact (Equiv.sum_comp (Equiv.addRight (-y)) (pole 0)).trans (green_center _)
    intro z
    rw [mulVec_mulVec,(shift_lap _).eq,← mulVec_mulVec,shift_at,single_drop]
    simp [← sub_eq_add_neg,sub_eq_zero]
  rw [← hh,shift_at,sub_eq_add_neg]

theorem reciprocal (x y : Site n) : pole y x = pole x y := by
  unfold pole
  rw [← dot_eq x (inverseL n *ᵥ dot y),dotProduct_mulVec,← mulVec_transpose,
    (show (inverseL n).IsSymm from kernel_symm ..).eq,dotProduct_comm,dot_eq]

theorem reversal (x : Site n) : pole 0 (-x) = pole 0 x := by
  have he := relocate 0 x
  rw [reciprocal,zero_sub] at he
  exact he.symm

theorem swap_step (a : Bool) : Prod.swap (step (n:=n) a) = step (!a) := by cases a <;> rfl

theorem pole_swap (x : Site n) : pole 0 x.swap = pole 0 x := by
  have h : (fun z : Site n => pole 0 z.swap) = pole 0 := by
    apply unique_pole
    · exact (Equiv.sum_comp (Equiv.prodComm (Coord n) (Coord n)) (pole 0)).trans (green_center _)
    intro z
    have he := single_drop z.swap 0
    rw [lap_at,Fintype.sum_bool] at he ⊢
    have h₀ : z.swap = 0 ↔ z = 0 := by simp [Prod.ext_iff,and_comm]
    simp only [Prod.swap_add,Prod.swap_sub,swap_step,Bool.not_false,Bool.not_true,h₀,add_comm] at he ⊢
    exact he
  exact congrFun h x

theorem pole_step (i : Bool) :
    pole (0:Site n) (step i) = pole (0:Site n) (step false) := by
  cases i
  · rfl
  exact pole_swap (step false)

def drop (n : ℕ) := (1 - 1/vol n)/4

theorem quarter (n : ℕ) (a : Bool) : pole (0:Site n) 0 - pole (0:Site n) (step a) = drop n := by
  have ht := single_drop (0:Site n) 0
  rw [lap_at,Fintype.sum_bool] at ht
  simp only [zero_add,zero_sub,reversal,pole_step,ite_true] at ht
  rw [pole_step,drop]
  linarith

end Height
end Plaquette
