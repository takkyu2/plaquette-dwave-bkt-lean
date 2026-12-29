module

public import Plaquette.HedgeTag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real insertion algebra for the two real charge combinations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Book (I : Type) := Fock I → ℝ
abbrev Insert (I : Type) := Module.End ℝ (Book I)

def tag (i : I) : Insert I where
  toFun M s := if i ∈ s then 0 else M (insert i s)
  map_add' M N := by funext s; by_cases h : i ∈ s <;> simp [h]
  map_smul' z M := by funext s; by_cases h : i ∈ s <;> simp [h]

omit [Fintype I] in
theorem tag_at (i : I) (M : Book I) (s : Fock I) :
    tag i M s = if i ∈ s then 0 else M (insert i s) := rfl

omit [Fintype I] in
theorem tag_twice (i : I) : tag i * tag i = 0 := by
  ext M s
  simp [tag_at]

omit [Fintype I] in
theorem tag_comm (i j : I) : Commute (tag i) (tag j) := by
  by_cases he : i = j
  · rw [he]
  show tag i * tag j = tag j * tag i
  ext M s
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [tag_at,hi,hj,he,Ne.symm he,insert_comm j i]

def act : (I → ℝ) →ₗ[ℝ] Insert I where
  toFun w := ∑ i, w i • tag i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' z w := by simp [mul_smul,Finset.smul_sum]

theorem act_at (w : I → ℝ) (M : Book I) (s : Fock I) :
    act w M s = ∑ i, w i * tag i M s := by
  change (∑ i, w i • tag i) M s = _
  simp [LinearMap.sum_apply,Finset.sum_apply]


theorem act_eq (w : I → ℝ) : act w = ∑ i, w i • tag i := rfl

theorem act_comm (u v : I → ℝ) : Commute (act u) (act v) := by
  rw [act_eq,act_eq]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    ((tag_comm i j).smul_left _).smul_right _

abbrev Form (I : Type) := Insert I →ₗ[ℝ] ℝ

def form (M : Book I) (Z : ℝ) : Form I where
  toFun A := A M ∅ / Z
  map_add' x y := by simp [add_div]
  map_smul' z x := by simp [mul_div_assoc]

abbrev Line (I : Type) := I → ℝ
abbrev Pair (I : Type) := Bool → Line I

end Rose
end Surface
end Plaquette
