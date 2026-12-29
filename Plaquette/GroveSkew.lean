module

public import Plaquette.GroveNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A skew first variation has only a quadratic operator cost. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

variable [Nonempty κ]

theorem skew {A : CM κ} (ha : Aᴴ = -A) :
    ‖1 + A‖ ≤ 1 + ‖A‖^2/2 := by
  have he := l2_opNorm_conjTranspose_mul_self (1 + A)
  rw [conjTranspose_add,conjTranspose_one,ha,← sub_eq_add_neg,
    sub_mul,one_mul,mul_add,mul_one,show 1 + A - (A + A * A) = 1 - A*A by abel] at he
  have hn : ‖(1:CM κ) - A*A‖ ≤ 1 + ‖A‖*‖A‖ :=
    (norm_sub_le _ _).trans (add_le_add (by simp) (norm_mul_le A A))
  rw [he] at hn
  nlinarith [sq_nonneg (‖A‖^2),sq_nonneg ‖A‖]

theorem quadratic_bound (A : CM κ) :
    ‖(1-A)ᴴ * (1+A)‖ ≤ Real.exp (3*‖A‖^2) := by
  have he : (1-A)ᴴ * (1+A) = 1 + (A-Aᴴ) - Aᴴ*A := by
    rw [conjTranspose_sub,conjTranspose_one,sub_mul,one_mul,mul_add,mul_one]
    abel
  rw [he]
  have hh := skew (A:=A-Aᴴ) (by rw [conjTranspose_sub,conjTranspose_conjTranspose,neg_sub])
  have hw : ‖A-Aᴴ‖ ≤ 2*‖A‖ := (norm_sub_le _ _).trans (by rw [l2_opNorm_conjTranspose,two_mul])
  refine (norm_sub_le _ _).trans (?_ : _ ≤ Real.exp _)
  rw [l2_opNorm_conjTranspose_mul_self]
  have ht := Real.add_one_le_exp (3*‖A‖^2)
  nlinarith only [ht,hh,pow_le_pow_left₀ (norm_nonneg _) hw 2]

end Grove
end Surface
end Plaquette
