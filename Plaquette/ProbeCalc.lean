module

public import Plaquette.Axial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! An exact cubic identity for a linearly corrected local observable.
It only uses that the bare observable commutes with the unperturbed energy. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ]

def double (H A : Sq κ) := lie A (lie H A)

theorem bracket_norm [DecidableEq κ] {A B : Sq κ} {a b : ℝ} (hu : ‖A‖ ≤ a) (hv : ‖B‖ ≤ b) :
    ‖lie A B‖ ≤ 2*a*b :=
  (lie_norm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hv
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hu)))

theorem lie_clip {A P : Sq κ} (hc : Commute P A) (B : Sq κ) :
    P * lie A B * P = lie A (P*B*P) := by
  rw [lie,lie,mul_sub,sub_mul,← Matrix.mul_assoc P A,hc.eq]
  simp only [Matrix.mul_assoc,hc.symm.eq]
  rw [← Matrix.mul_assoc P A,hc.eq,Matrix.mul_assoc]

theorem lie_clip' {A P : Sq κ} (hc : Commute P A) (B : Sq κ) :
    P * lie B A * P = lie (P*B*P) A := by
  rw [lie_flip B,mul_neg,neg_mul,lie_clip hc,lie_flip A,neg_neg]

theorem double_change {A C H T R U V : Sq κ} (hh : Commute H A)
    (hc : lie H C = lie (T-R) A) (g : ℝ) :
    lie (U - g • V) (lie (H + g • T) (A - g • C)) =
    g • lie U (lie R A) - g^2 • (lie V (lie R A) + lie U (lie T C)) +
      g^3 • lie V (lie T C) := by
  have he : lie (H + g • T) (A - g • C) =
      g • lie R A - g^2 • lie T C := by
    rw [lie_sub,lie_both,lie_scale,lie_eq_zero hh,zero_add,lie_smul,lie_both,hc,lie_diff,lie_scale]
    module
  rw [he]
  simp only [lie_sub,lie_smul,lie_diff,lie_scale]
  module

theorem first_correct {A S T H P : Sq κ} (hh : Commute H A)
    (hs : lie S H = -P) :
    lie H (lie S A) = lie (T - (T-P)) A := by
  rw [lie_deriv,lie_flip H S,hs,neg_neg,lie_eq_zero hh,lie_zero,add_zero,sub_sub_cancel]

theorem matched_entry {P A X T W S : Sq κ} (hP : Pᵀ = P)
    (ha : Aᵀ = A) (ht : Tᵀ = T) (hw : Wᵀ = W)
    (hs : Sᵀ = -S) (hc : Commute P A) (hx : A*X = 0)
    (he : S*P = X) (hb : P*T*X = W) :
    P * lie T (lie S A) * P = lie W A := by
  have hd : (lie S A)ᵀ = lie S A := by rw [lie_tr,hs,ha,lie_neg,neg_neg]
  have hk : lie S A * P = X * A := by
    rw [lie,sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,hc.symm.eq,← Matrix.mul_assoc,
      he,hx,sub_zero]
  have h₁ : P*T*lie S A*P = W*A := by
    rw [Matrix.mul_assoc,hk,← Matrix.mul_assoc,hb]
  have h₂ := congrArg Matrix.transpose h₁
  rw [transpose_mul,transpose_mul,transpose_mul,transpose_mul,hP,hd,ht,hw,ha] at h₂
  rw [lie,show lie W A = W*A-A*W from rfl,mul_sub,sub_mul,← Matrix.mul_assoc P T,h₁,
    ← h₂]
  simp only [Matrix.mul_assoc]

end Lattice
end Plaquette
