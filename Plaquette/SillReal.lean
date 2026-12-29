module

public import Plaquette.SillHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Doubled charge projection and compression of the analytic energy perturbation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Bank
namespace Alcove
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι] {k : ℕ}
    {K X Y : Sq (Full ι × Bool)}

set_option synthInstance.maxSize 4096
open Charge.Ladder Net Square

theorem panel_at (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    floorP ι k = realH (pane ι k) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h : i = j
  · subst j
    by_cases he : i.val.card = k <;> cases b <;> cases c <;> simp [he,floorP,realH,pane,copy,rename,panel,dbl,count]
  have hu : i.val ≠ j.val := mt Subtype.ext h
  cases b <;> cases c <;> simp [floorP,realH,pane,copy,rename,panel,dbl,h,hu]

theorem real_slide {A B : CM (Fock ι)} (h : Commute A B) : Commute (realH A) (realH B) := by
  rw [Commute,SemiconjBy,realH,realH,← dbl_mul,← dbl_mul,← copy_mul,h.eq,copy_mul]

variable {n r m : ℕ} {P I E : Type} [DecidableEq P] [Fintype P] [Fintype E]
  (c : Cell P I E) (β : ℝ) (w a : LinkField n)

omit [Fintype ι] in
theorem cut_basic (k : ℕ) (A : Op ι) :
    cut k ((-β) • dbl (liftR (block none A))) = dbl (liftR ((-β) • block (some k) A)) := by
  rw [dbl_real]
  rfl

theorem cut_change (k : ℕ) :
    cut k ((-β) • ∑ e, changeEdge c w a e) =
    symmPart (dbl (delta (edgeGen c (some k) β) w a)) := by
  simp only [delta,dbl_sum,even_sum,dbl_add,edgeGen,transpose_smul,dbl_scale,
    ← smul_add,even_scale,← smul_sum]
  ext i j
  simp only [cut,submatrix_apply,Matrix.smul_apply,Matrix.sum_apply]
  rfl

theorem slice_doubled (n r m : ℕ) (j : ℤ) :
    slice (doubled n r m) j = realH (pane _ j) := by rw [slice,doubled_op];rfl

theorem slice_cut (n r m k : ℕ) :
    slice (doubled n r m) k = floorP _ k := by rw [slice_doubled,panel_at]

end Alcove
end Plaquette
