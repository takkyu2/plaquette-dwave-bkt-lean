module

public import Plaquette.Colors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Conjugation by one cell parity changes precisely the signs on its incident bonds. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor NormedSpace Net
open scoped Matrix.Norms.Operator
variable {κ : Type} {n : ℕ}

namespace Board
variable (C : Board κ n) (x : Site n)
def flip : Signed κ κ :=
  ⟨Equiv.refl _, fun i => bit (C.p i x), fun _ => bit_sq _⟩

theorem hop_flip {i j : κ} {f : Bond n} (h : C.v f i j ≠ 0) :
    bit (C.p i x) * bit (C.p j x) = tag (starAt x) f := by
  rw [C.hop f i j h x,tag]
  split <;> cases h : C.p j x <;> norm_num [bit]

variable [Fintype κ] [DecidableEq κ]
theorem flip_base (s : Finset (Bond n)) :
    C.base (s ∆ starAt x) = (C.flip x).push (C.base s) := by
  have hh : (C.flip x).push C.h = C.h := by
    ext i j
    change bit (C.p i x) * bit (C.p j x) * C.h i j = _
    by_cases h : C.h i j = 0
    · rw [h,mul_zero]
    rw [C.rest i j h,bit_sq,one_mul]
  rw [base,base,map_add,hh,map_sum]
  refine congrArg _ (sum_congr rfl fun f _ => ?_)
  ext i j
  change _ = bit (C.p i x) * bit (C.p j x) * C.on s f i j
  simp only [on,Matrix.smul_apply,smul_eq_mul,tag_toggle]
  by_cases h : C.v f i j = 0
  · simp [h]
  rw [C.hop_flip x h]
  ring

theorem invariant (β : ℝ) (s : Finset (Bond n)) :
    C.value (s ∆ starAt x) β = C.value s β := by
  rw [value,value,flip_base,← map_smul,← Signed.push_exp,Signed.traceR]

end Board
end Odd
end Plaquette
