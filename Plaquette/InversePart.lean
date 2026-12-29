module

public import Plaquette.ThetaFront
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The complementary block of the inverse and completion of the displaced dual square. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Jacobi
open Tensor

variable {I : Type} [Fintype I] {A B : Sq (Option I)}

theorem pull_tail (ha : Nice A) (hb : Inverts A B) (x : V (Option I)) :
    schur A *ᵥ rear (B *ᵥ x) = rear x - x none • off A := by
  have h := tail_eq ha (B *ᵥ x)
  rw [hb] at h
  exact eq_sub_of_add_eq h.symm

theorem sub_inverse (ha : Nice A) (hb : Inverts A B) :
    Inverts (schur A) (block B) := by
  intro x
  have hh : rear (B *ᵥ join 0 x) = block B *ᵥ x := by
    funext i
    change B (some i) ⬝ᵥ join 0 x = _
    rw [dot_join]
    simp only [join,mul_zero,zero_add]
    rfl
  rw [← hh,pull_tail ha hb]
  simp only [join,zero_smul,sub_zero]
  rfl

theorem solve_tail (ha : Nice A) (hb : Inverts A B) (x : V (Option I)) :
    block B *ᵥ (rear x-x none • off A) = rear (B *ᵥ x) := by
  apply (schur_nice ha).inj
  rw [sub_inverse ha hb,pull_tail ha hb]

theorem dual_pivot (ha : Nice A) (hb : Inverts A B) (x : V (Option I)) :
    q B x = x none ^ 2 / center A + q (block B) (rear x-x none • off A) := by
  have hh := head_eq ha (B *ᵥ x)
  rw [hb] at hh
  rw [q,dot_join,q,solve_tail ha hb,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  have hc := head_pos ha
  field_simp
  linarith only [congrArg (fun a : ℝ => x none * a) hh]

end Jacobi
end Plaquette
