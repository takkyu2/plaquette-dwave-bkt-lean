module

public import Plaquette.RealRate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Growth of the non-symmetric heat kernel and the scalar cost of changing basis. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Beads
open Tensor Plaquette.Lattice NormedSpace

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem growth {X : Sq κ} {c : ℝ} (h : ∀ μ, Law μ → μ X ≤ c) {u : ℝ} (hu : 0 ≤ u) :
    ‖exp (u • X)‖ ≤ Real.exp (c*u) := by
  apply norm_of_form (Real.exp_pos _).le
  intro x
  let y := fun t : ℝ => exp (t • X) *ᵥ x
  let f := fun t : ℝ => (y t ⬝ᵥ y t) * Real.exp (-(c*t+c*t))
  let f' := fun t : ℝ => 2*(y t ⬝ᵥ (X *ᵥ y t)) * Real.exp (-(c*t+c*t)) +
    (y t ⬝ᵥ y t) * (Real.exp (-(c*t+c*t)) * (-(c+c)))
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have hh := (hasDerivAt_id' t).const_mul c
    simpa only [mul_one] using! (evolution_deriv X x t).fun_mul ((hh.fun_add hh).neg.exp)
  have ht (t : ℝ) : f' t ≤ 0 := by
    unfold f'
    linarith only [mul_le_mul_of_nonneg_right (upper_form h (y t)) (Real.exp_pos (-(c*t+c*t))).le]
  have hm := antitone_of_deriv_nonpos (f:=f)
    (fun t => (hd t).differentiableAt) (fun t => by rw [(hd t).deriv]; exact ht t)
  have hw := hm hu
  simp only [f,y,mul_zero,zero_smul,exp_zero,one_mulVec,one_pow,div_one,Real.exp_zero,
    Real.exp_neg,Real.exp_add,← sq,← div_eq_mul_inv] at hw
  exact (div_le_iff₀ (by positivity)).mp hw |>.trans_eq (mul_comm ..)

theorem undo (S X : Sq κ) (g t : ℝ) :
    exp (t • X) = rot S (-g) (exp (t • rot S g X)) := by
  have hv : exp ((-g) • S) = (exp (g • S))⁻¹ := by rw [neg_smul,Matrix.exp_neg]
  have ht := Matrix.isUnit_exp (g • S)
  have hu : (exp (g • S))⁻¹ * exp (g • S) = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ht)
  rw [← rot_scale S g t,rot,rot,neg_neg,hv,Matrix.exp_conj _ _ ht,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,Matrix.mul_assoc,hu,mul_one]

theorem exponential_cost {X : Sq κ} {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • X)‖ ≤ Real.exp (‖X‖*t) :=
  growth (fun _ h => (le_abs_self _).trans (h.bound X)) ht

theorem after_similarity {S X : Sq κ} {c g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    (h : ∀ μ, Law μ → μ (rot S g X) ≤ c) :
    ‖exp (t • X)‖ ≤ Real.exp (2*‖S‖*g + c*t) := by
  have hu : ‖exp ((-g) • S)‖ ≤ Real.exp (‖S‖*g) := by
    rw [neg_smul,← smul_neg]
    exact (exponential_cost hg).trans_eq (by rw [norm_neg])
  rw [undo S X g t,rot,neg_neg]
  exact (product_le (product_le hu (growth h ht)) (exponential_cost hg)).trans_eq
    (by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring)

end Beads
end Plaquette
