module

public import Plaquette.ThetaOne
public import Plaquette.InversePart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Partial transform with a real triangular shear. This covers all cross terms and both shifts. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Jacobi
open Tensor

variable {I : Type} [Fintype I] {A B : Sq (Option I)}

def joint (A : Sq (Option I)) (x y : V (Option I)) (m : ℤ) (k : ZV I) :=
  cold (center A) (x none) (y none) m *
    wave (schur A) (rear x) (rear y + ((m:ℝ)-y none) • off A) k

theorem wave_pivot (ha : Nice A) (x y : V (Option I)) (m : ℤ) (k : ZV I) :
    wave A x y (join m k) =
      hot (center A) (x none + off A ⬝ᵥ (z k+rear x)) (y none) m *
      wave (schur A) (rear x) (rear y + (-y none) • off A) k := by
  unfold wave hot
  rw [q_pivot ha,dot_join,← piece_add,dotProduct_add (z k+rear x),dotProduct_smul,smul_eq_mul,
    dotProduct_comm _ (off A)]
  change piece (center A * (((m:ℝ)+x none)+off A ⬝ᵥ (z k+rear x))^2 +
    q (schur A) (z k+rear x)) (((m:ℝ)+x none)*y none+(z k+rear x) ⬝ᵥ rear y) = _
  congr 1 <;> ring

theorem joint_pivot (A : Sq (Option I)) (x y : V (Option I)) (m : ℤ) (k : ZV I) :
    joint A x y m k =
      cold (center A) (x none + off A ⬝ᵥ (z k+rear x)) (y none) m *
      wave (schur A) (rear x) (rear y + (-y none) • off A) k := by
  unfold joint wave cold
  rw [← piece_add,← piece_add,dotProduct_add (z k+rear x),dotProduct_add (z k+rear x),
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm _ (off A)]
  congr 1
  ring

theorem dual_step (ha : Nice A) (hb : Inverts A B) (x y : V (Option I))
    (m : ℤ) (k : ZV I) :
    dual B x y (join m k) = cold (center A) (x none) (y none) m *
      dual (block B) (rear x) (rear y + ((m:ℝ)-y none) • off A) k := by
  unfold dual cold
  rw [dual_pivot ha hb,dot_join,← piece_add,← sub_sub]
  rfl

theorem single_swap (ha : Nice A) (x y : V (Option I)) (k : ZV I) :
    (∑' m, wave A x y (join m k)) =
      (constant (center A):ℂ) * ∑' m, joint A x y m k := by
  simp_rw [wave_pivot ha,joint_pivot]
  rw [tsum_mul_right,tsum_mul_right,scalar (head_pos ha),mul_assoc]

theorem joint_sum (ha : Nice A) (x y : V (Option I)) :
    Summable fun u : ℤ × ZV I => joint A x y u.1 u.2 := by
  have h₁ := scalar_sum (head_pos ha) (y none)
  have h₂ := (wave_sum (schur_nice ha) (rear x) 0).norm
  apply Summable.of_norm_bounded (summable_mul_of_summable_norm h₁.norm h₂.norm)
  intro u
  simp only [joint,norm_mul,cold,wave,piece_norm,le_refl]

end Jacobi
end Plaquette
