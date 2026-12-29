module

public import Plaquette.Vicinity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Norm bounds for conjugation by an exponential of a real skew
matrix. The norm of the generator itself is not used. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

def rot (S : Sq κ) (t : ℝ) (B : Sq κ) := exp (t • S) * B * exp ((-t) • S)

theorem rot_zero (S B : Sq κ) : rot S 0 B = B := by simp [rot]

theorem rot_add (S : Sq κ) (t : ℝ) (A B : Sq κ) :
    rot S t (A+B) = rot S t A + rot S t B := by simp [rot,mul_add,add_mul]

theorem rot_scale (S : Sq κ) (t u : ℝ) (A : Sq κ) :
    rot S t (u • A) = u • rot S t A := by simp [rot]

theorem rot_deriv (S B : Sq κ) (t : ℝ) :
    HasDerivAt (fun s => rot S s B) (rot S t (lie S B)) t := by
  have hl := (hasDerivAt_exp_smul_const S t).mul_const B
  have hr := (hasDerivAt_exp_smul_const' S (-t)).scomp t (hasDerivAt_id' t).neg
  convert hl.mul hr using 1
  · rfl
  simp only [rot,lie,Function.comp_apply,neg_smul,one_smul,mul_neg,
    mul_sub,sub_mul,Matrix.mul_assoc]
  abel

theorem rot_orth {S : Sq κ} (h : Sᵀ = -S) (t : ℝ) :
    exp ((-t) • S) = (exp (t • S))ᵀ ∧ exp ((-t) • S) * exp (t • S) = 1 := by
  constructor
  · rw [← exp_transpose,transpose_smul,h,smul_neg,neg_smul]
  · rw [neg_smul,← Matrix.exp_add_of_commute (-(t • S)) (t • S) ((Commute.refl (t • S)).neg_left),neg_add_cancel,exp_zero]

theorem rot_bound {S : Sq κ} (h : Sᵀ = -S) (t : ℝ) (A : Sq κ) :
    ‖rot S t A‖ ≤ ‖A‖ := by
  obtain ⟨ht,ho⟩ := rot_orth h t
  rw [ht] at ho
  have he : ‖exp (t • S)‖ ≤ 1 := by
    have hh : ‖exp (t • S)‖^2 ≤ 1 := by
      rw [← gram_norm,ho]
      exact short (show Projection (1:Sq κ) from ⟨transpose_one,mul_one _⟩)
    nlinarith
  rw [rot,ht]
  exact (product_le (product_le he le_rfl) ((norm_tr _).le.trans he)).trans_eq
    (by rw [one_mul,mul_one])

theorem segment_bound {f f' : ℝ → Sq κ} {g c : ℝ} (hg : 0 ≤ g)
    (hd : ∀ t, HasDerivAt f (f' t) t) (he : ∀ t, 0 ≤ t → t ≤ g → ‖f' t‖ ≤ c) :
    ‖f g - f 0‖ ≤ c * g := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := g)
    (f := f) (f' := f') (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => he x hx.1 hx.2.le) g ⟨hg,le_rfl⟩
  rwa [sub_zero] at h

variable {S : Sq κ} (hs : Sᵀ = -S)
include hs

theorem rot_speed (B : Sq κ) {g : ℝ} (hg : 0 ≤ g) :
    ‖rot S g B - B‖ ≤ ‖lie S B‖ * g := by
  have h := segment_bound hg (rot_deriv S B) (fun t _ _ => rot_bound hs t _)
  rwa [rot_zero] at h

theorem rot_accel (B : Sq κ) {g : ℝ} (hg : 0 ≤ g) :
    ‖rot S g B - B - g • lie S B‖ ≤ ‖lie S (lie S B)‖ * g^2 := by
  have hd (t : ℝ) : HasDerivAt (fun s => rot S s B - B - s • lie S B)
      (rot S t (lie S B) - lie S B) t := by
    simpa only [one_smul] using ((rot_deriv S B t).sub_const B).fun_sub
      ((hasDerivAt_id' t).smul_const (lie S B))
  have ht := segment_bound hg hd (fun t h₁ h₂ => (rot_speed hs (lie S B) h₁).trans
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
  rw [rot_zero,sub_self,zero_smul,sub_zero,sub_zero,mul_assoc,← sq] at ht
  exact ht

end Lattice
end Plaquette
