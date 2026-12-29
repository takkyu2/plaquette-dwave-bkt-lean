module

public import Plaquette.GroveExpand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Insertion operators on the commutative algebra of paired labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Hedge
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]


abbrev Book (I : Type) := Fock I → ℂ
abbrev Op (I : Type) := Module.End ℂ (Book I)

def tag (i : I) : Op I where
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

def act : (I → ℂ) →ₗ[ℂ] Op I where
  toFun w := ∑ i, w i • tag i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' z w := by simp [mul_smul,Finset.smul_sum]

theorem act_at (w : I → ℂ) (M : Book I) (s : Fock I) :
    act w M s = ∑ i, w i * tag i M s := by
  change (∑ i, w i • tag i) M s = _
  simp [LinearMap.sum_apply,Finset.sum_apply]

def poly (M : Book I) (w : I → ℂ) := ∑ s, Grove.mon w s * M s

omit [DecidableEq I] in
theorem at_zero (M : Book I) : poly M 0 = M ∅ := by
  unfold poly
  rw [sum_eq_single ∅]
  · simp [Grove.mon]
  · intro s _ h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    rw [Grove.mon,prod_eq_zero hi (by rfl),zero_mul]
  simp

end Hedge
end Surface
end Plaquette
