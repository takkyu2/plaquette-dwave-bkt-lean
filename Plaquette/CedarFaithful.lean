module

public import Plaquette.CedarInvert
public import Plaquette.CedarResidual
import Mathlib.Analysis.InnerProductSpace.Positive

/-! A faithful state on the full half-box algebra. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

omit [DecidableEq κ] in
theorem faithful (hc : C.PosDef) (hd : D.PosSemidef) :
    0 ≤ br C D ∧ (br C D = 0 → D = 0) := by
  obtain ⟨m,v,rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hd
  simp only [star_trivial,br_comm C,br_sum,br_rank]
  have hn (i : Fin m) (_ : i ∈ univ) : 0 ≤ v i ⬝ᵥ C *ᵥ v i := q_nonneg hc.posSemidef _
  refine ⟨sum_nonneg hn,fun he => sum_eq_zero fun i hi => ?_⟩
  have hx := (sum_eq_zero_iff_of_nonneg hn).mp he i hi
  have hv := hc.mulVec_injective (((q_zero hc.posSemidef _).mp hx).trans (mulVec_zero C).symm)
  simp [hv]

omit [DecidableEq κ] in
theorem strict (hc : C.PosDef) (X : Sq κ) :
    0 ≤ br C (X*C*Xᵀ) ∧ (br C (X*C*Xᵀ) = 0 → X = 0) := by
  have hps : (X*C*Xᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hc.posSemidef.mul_mul_conjTranspose_same X
  refine ⟨(faithful hc hps).1,fun h => ?_⟩
  have hz := (faithful hc hps).2 h
  have he (v : κ → ℝ) : Xᵀ *ᵥ v = 0 := by
    apply hc.mulVec_injective
    rw [mulVec_zero,← q_zero hc.posSemidef, mulVec_transpose X v,← dotProduct_mulVec,
      ← mulVec_transpose X v,mulVec_mulVec,mulVec_mulVec,hz,zero_mulVec,
      dotProduct_zero]
  classical
  apply transpose_injective
  rw [transpose_zero]
  exact ext_of_mulVec_single fun i => (he _).trans (zero_mulVec _).symm

theorem exists_positive [Nonempty κ] (hs : (lift A T r).IsSymm)
    (hg : Generates A T) (hr : ∀ i, 0 < r i) :
    ∃ C : Sq κ, C.PosDef ∧ ∃ e : ℝ, action A T r C = e • C := by
  obtain ⟨C,hc,hn,e,he,hm⟩ := maximum A T r
  obtain ⟨hd,hz⟩ := residual hs hc he hm
  have hpd := definite hg hr hc hn hd
  exact ⟨C,hpd,e,(sub_eq_zero.mp ((faithful hpd hd).2 hz)).symm⟩

end Cedar
end Plaquette
