module

public import Plaquette.Cedar
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The Rayleigh quotient on the nonnegative cone. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

open scoped Matrix.Norms.Frobenius

omit [DecidableEq κ] in
theorem cont (A : Sq κ) (T : ι → Sq κ) (r : ι → ℝ) :
    Continuous (action A T r) := by
  unfold action joint
  fun_prop

omit [DecidableEq κ] in
theorem cont_br {f g : Sq κ → Sq κ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun X => br (f X) (g X)) := by
  simp only [br_entries]
  fun_prop

theorem maximum [Nonempty κ] (A : Sq κ) (T : ι → Sq κ) (r : ι → ℝ) :
    ∃ C : Sq κ, C.PosSemidef ∧ C ≠ 0 ∧ ∃ e : ℝ,
      br C (action A T r C) = e * br C C ∧
      ∀ X : Sq κ, X.PosSemidef → br X (action A T r X) ≤ e * br X X := by
  let S := Metric.sphere (0 : Sq κ) 1 ∩ {X : Sq κ | X.PosSemidef}
  let q := fun X => br X (action A T r X) / br X X
  have hk : IsCompact S := (isCompact_sphere _ _).inter_right isClosed_setOfPred_posSemidef
  have normed {X : Sq κ} (hx : X.PosSemidef) (hn : X ≠ 0) : ‖X‖⁻¹ • X ∈ S := by
    refine ⟨?_,hx.smul (by positivity : 0 ≤ ‖X‖⁻¹)⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have nz {X : Sq κ} (h : X ∈ S) : X ≠ 0 := by
    intro e
    have hy := h.1
    simp [e] at hy
  have hq : ContinuousOn q S :=
    (cont_br continuous_id (cont A T r)).continuousOn.div
      (cont_br continuous_id continuous_id).continuousOn fun _ hx => (br_positive (nz hx)).ne'
  obtain ⟨C,hc,hm⟩ := hk.exists_isMaxOn ⟨_,normed PosSemidef.one one_ne_zero⟩ hq
  refine ⟨C,hc.2,nz hc,q C,(div_mul_cancel₀ _ (br_positive (nz hc)).ne').symm,?_⟩
  intro X hx
  by_cases hn : X = 0
  · simp [hn,br]
  apply (div_le_iff₀ (br_positive hn)).mp
  have h : q (‖X‖⁻¹ • X) ≤ q C := hm (normed hx hn)
  unfold q at h
  rw [homogeneous,br_smul,smul_br,br_smul,smul_br] at h
  have hp := inv_ne_zero (norm_ne_zero_iff.mpr hn)
  rwa [mul_div_mul_left _ _ hp,mul_div_mul_left _ _ hp] at h

end Cedar
end Plaquette
