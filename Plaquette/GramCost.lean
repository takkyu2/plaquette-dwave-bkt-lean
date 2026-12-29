module

public import Plaquette.PairCar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The two derivatives of the reflection Gram form and the exact square remainder. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]


structure Germ (C : Type) where
  val : C → ℝ
  first : C → ℝ
  second : C → ℝ

namespace Germ

def gram (A B : Germ C) := A.second ⬝ᵥ B.val + A.val ⬝ᵥ B.second + 2*(A.first ⬝ᵥ B.first)

def turnBy (A : Germ C) (L : Sq C) : Germ C :=
  ⟨A.val,A.first + L *ᵥ A.val,
    A.second + (2:ℝ) • (L *ᵥ A.first) + L *ᵥ L *ᵥ A.val⟩

omit [DecidableEq C] in
theorem gram_self (A : Germ C) : A.gram A = 2 * (A.second ⬝ᵥ A.val + A.first ⬝ᵥ A.first) := by
  rw [gram,dotProduct_comm A.val]
  ring

omit [DecidableEq C] in
theorem square (A B : Germ C) (h : A.val = B.val) (L : Sq C) :
    (A.turnBy L).gram (B.turnBy (-L)) =
      (A.gram A + B.gram B)/2 + A.val ⬝ᵥ ((L * Lᵀ - Lᵀ * L) *ᵥ A.val) -
      ((A.turnBy L).first - (B.first + Lᵀ *ᵥ A.val)) ⬝ᵥ
        ((A.turnBy L).first - (B.first + Lᵀ *ᵥ A.val)) := by
  have e (v : C → ℝ) : A.val ⬝ᵥ (L *ᵥ v) = (Lᵀ *ᵥ A.val) ⬝ᵥ v := by
    rw [dotProduct_mulVec,mulVec_transpose]
  have he : A.val ⬝ᵥ ((L * Lᵀ) *ᵥ A.val) = (Lᵀ *ᵥ A.val) ⬝ᵥ (Lᵀ *ᵥ A.val) := by
    rw [← mulVec_mulVec,e]
  simp only [gram,turnBy,← h,neg_mulVec,mulVec_neg,neg_neg,
    sub_mulVec,sub_dotProduct,dotProduct_sub,dotProduct_add,add_dotProduct,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,dotProduct_neg,he,gram_quad,
    dotProduct_comm (L *ᵥ A.first) A.val,dotProduct_comm (L *ᵥ L *ᵥ A.val) A.val,e]
  simp only [dotProduct_comm A.val A.second,dotProduct_comm A.val B.second,dotProduct_comm (L *ᵥ A.val) A.first,
    dotProduct_comm (Lᵀ *ᵥ A.val) A.first,dotProduct_comm B.first A.first,
    dotProduct_comm B.first (L *ᵥ A.val),dotProduct_comm B.first (Lᵀ *ᵥ A.val),
    dotProduct_comm (L *ᵥ A.val) (Lᵀ *ᵥ A.val)]
  ring

omit [DecidableEq C] in
theorem reflect (A B : Germ C) (h : A.val = B.val) (L : Sq C) {q : ℝ}
    (hL : ∀ v, v ⬝ᵥ ((L * Lᵀ - Lᵀ * L) *ᵥ v) ≤ q * (v ⬝ᵥ v)) :
    (A.turnBy L).gram (B.turnBy (-L)) ≤ (A.gram A + B.gram B)/2 + q * (A.val ⬝ᵥ A.val) := by
  rw [square _ _ h]
  exact (sub_le_self _ (quad_self _)).trans (add_le_add le_rfl (hL _))

end Germ

end Surface
end Plaquette
