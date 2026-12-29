module

public import Plaquette.Rotate3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! A comparison principle for exponential similarity. No skewness or self-adjointness is assumed. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Beads
open Tensor Plaquette.Lattice NormedSpace

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem fence {S A : Sq κ} {c M g : ℝ} (hm : 1 ≤ M)
    (h : ∀ t ∈ Set.Icc 0 g, ‖rot S t (lie S A)‖ ≤
      M * Real.exp (c*t) * c * ‖A‖) :
    ∀ t ∈ Set.Icc 0 g, ‖rot S t A‖ ≤ M * Real.exp (c*t) * ‖A‖ := by
  have hb (t : ℝ) : HasDerivAt (fun u => M * Real.exp (c*u) * ‖A‖)
      (M * Real.exp (c*t) * c * ‖A‖) t := by
    simpa only [mul_one,mul_assoc] using ((((hasDerivAt_id' t).const_mul c).exp).const_mul
      M).mul_const ‖A‖
  intro t ht
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f:=fun u => rot S u A) (f':=fun u => rot S u (lie S A)) (a:=0) (b:=g)
    (fun x _ => (rot_deriv S A x).continuousAt.continuousWithinAt)
    (fun x _ => (rot_deriv S A x).hasDerivWithinAt) ?_ hb
    (fun x hx => h _ ⟨hx.1,hx.2.le⟩) ht
  simpa only [rot_zero,mul_zero,Real.exp_zero,mul_one] using
    le_mul_of_one_le_left (norm_nonneg A) hm

theorem global_cost (S : Sq κ) {g : ℝ} (hg : 0 ≤ g) :
    ∃ n : ℕ, ∀ A : Sq κ, ∀ t ∈ Set.Icc 0 g, ‖rot S t A‖ ≤ 2^n * ‖A‖ := by
  let f (t : ℝ) := ‖exp (t • S)‖ * ‖exp ((-t) • S)‖
  have hc : Continuous f := by
    unfold f
    have hd : Continuous (fun t : ℝ => exp (t • S)) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const S t).continuousAt
    exact hd.norm.mul (hd.comp continuous_id.neg).norm
  obtain ⟨t,_,h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hg) hc.continuousOn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (f t) (by norm_num : (1:ℝ) < 2)
  refine ⟨n,fun A u hu => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((h hu).trans hn.le) (norm_nonneg A))
  unfold f rot
  exact (product_le (norm_mul_le ..) le_rfl).trans_eq (by ring)

theorem rot_sum {ι : Type} (S : Sq κ) (t : ℝ) (u : Finset ι) (f : ι → Sq κ) :
    rot S t (∑ i ∈ u, f i) = ∑ i ∈ u, rot S t (f i) := by
  simp only [rot,Matrix.mul_sum,Matrix.sum_mul]

end Beads
end Plaquette
