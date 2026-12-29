module

public import Plaquette.GasLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The effect of a distant change on one insertion in a sparse complex gas. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
namespace Orchard
open scoped Classical

variable {α : Type} [DecidableEq α] {A B D E : Finset α} {G : Contact α}
    {u v w : α → ℂ} {x : α} {K m : ℕ} {δ : ℝ}


def pay (w : α → ℂ) := fun i => ‖w i‖
def live (G : Contact α) (w : α → ℂ) (D : Finset α) := Sparse G (pay w) D
def ins (G : Contact α) (w : α → ℂ) (A : Finset α) (x : α) :=
  gas G w A / gas G w (A.erase x)

def up (G : Contact α) (w : α → ℂ) (B A : Finset α) := gas G w A / gas G w (A \ B)

omit [DecidableEq α] in
theorem small (w : α → ℂ) (A : Finset α) : 1 ≤ fee (pay w) A :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => norm_nonneg _))

theorem join (w : α → ℂ) (hx : x ∉ B) :
    fee (pay w) (insert x B) = fee (pay w) {x} * fee (pay w) B := by
  rw [fee,fee,fee,sum_singleton,sum_insert hx,mul_add,Real.exp_add]

variable (h : live G w D)

include h
omit [DecidableEq α] in
theorem live.valid (ha : A ⊆ D) : gas G w A ≠ 0 := Sparse.nonzero h (fun _ _ => le_rfl) ha

theorem live.single (ha : A ⊆ D) (hx : x ∈ D) :
    ‖(ins G w A x)⁻¹‖ ≤ fee (pay w) {x} := by
  have hs := Sparse.quot h (fun _ _ => le_rfl) ha (singleton_subset_iff.mpr hx)
  rw [ins,inv_div]
  simpa only [quotGas,sdiff_singleton_eq_erase] using hs

theorem live.rate (ha : A ⊆ D) (hx : x ∈ A) :
    ins G w A x = 1 + w x * quotGas G w (hood G D x) (A.erase x) := by
  have hh := (erase_subset x A).trans ha
  have he := gas_insert hh (notMem_erase x A) G w
  rw [insert_erase hx] at he
  rw [ins,he,add_div,div_self (h.valid hh),mul_div_assoc,quotGas]

theorem live.bound (ha : A ⊆ D) (hb : B ⊆ D) :
    ‖quotGas G w B A‖ ≤ fee (pay w) B := Sparse.quot h (fun _ _ => le_rfl) ha hb

theorem live.quotient (ha : A ⊆ D) (B : Finset α) (x : α) :
    quotGas G w (insert x B) A = (ins G w A x)⁻¹ * quotGas G w B (A.erase x) := by
  have he : A \ insert x B = A.erase x \ B := by ext; simp [and_assoc,and_left_comm]
  rw [quotGas,he,ins,inv_div,quotGas]
  have hu := h.valid ((erase_subset x A).trans ha)
  field_simp

end Orchard
end Polymer
end Plaquette
