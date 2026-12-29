module

public import Plaquette.PairDensity
public import Plaquette.NutScalar

/-! Passing between the full oriented electron basis and ordered CAR products. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Plaquette.Lattice
namespace Elm

variable {J : Type} [Fintype J] [DecidableEq J]
  {A : Sq J} {x y : J → ℝ} {e c : ℝ}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {μ : Op I →ₗ[ℝ] ℝ} {B H : Op I} {v : X → Bool → I}

def Orients (p : I × I → Prop) :=
  ∀ i j, i ≠ j → (p (i,j) ↔ ¬ p (j,i))

variable (p : I × I → Prop) [DecidablePred p]

omit [DecidableEq I] in
theorem once (f : I → I → Op I) :
    (∑ i : {ij // p ij}, f i.1.1 i.1.2) =
      ∑ i, ∑ j, if p (i,j) then f i j else 0 := by
  let g := fun i : I × I => if p i then f i.1 i.2 else 0
  have h := Fintype.sum_subtype_add_sum_subtype p g
  rw [Fintype.sum_prod_type] at h
  have hl (i : {ij // p ij}) : g i.val = f i.val.1 i.val.2 := ite_eq_left i.property
  have hr (i : {ij // ¬ p ij}) : g i.val = 0 := ite_eq_right i.property
  simp only [hl,hr,sum_const_zero,add_zero] at h
  exact h

omit [DecidableEq I] in
theorem twice (hp : Orients p) (f : I → I → Op I)
    (hd : ∀ i, f i i = 0) (hs : ∀ i j, f i j = f j i) :
    (2:ℝ) • (∑ i : {ij // p ij}, f i.1.1 i.1.2) = ∑ i, ∑ j, f i j := by
  rw [once,two_smul]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst j; simp [hd]
  by_cases hh : p (i,j)
  · rw [ite_eq_left hh,ite_eq_right ((hp i j he).mp hh),add_zero]
  rw [ite_eq_right hh,ite_eq_left (not_not.mp (mt (hp i j he).mpr hh)),zero_add,hs]

def duo (i j : I) := create order i * create order j

theorem swap (i j : I) : duo i j = -duo j i :=
  eq_neg_of_add_eq_zero_left (car_pp order order_injective i j)

theorem self (i : I) : duo i i = 0 := by
  apply (smul_eq_zero.mp (show (2:ℝ) • duo i i = 0 by
    rw [two_smul]; exact car_pp order order_injective i i)).resolve_left
  norm_num

def make (a : {ij // p ij}) := duo a.1.1 a.1.2

end Elm
end Plaquette
