module

public import Plaquette.CedarKernel

/-! Irreducibility upgrades a cone maximum to a definite matrix. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

def stable (C : Sq κ) : Subalgebra ℝ (Sq κ) where
  carrier := {X | ∀ v, C *ᵥ v = 0 → C *ᵥ (Xᵀ *ᵥ v) = 0}
  add_mem' := by
    intro X Y hX hY v hv
    rw [transpose_add,add_mulVec,mulVec_add,hX v hv,hY v hv,add_zero]
  mul_mem' := by
    intro X Y hX hY v hv
    rw [transpose_mul,← mulVec_mulVec]
    exact hY _ (hX _ hv)
  algebraMap_mem' := by
    intro a v hv
    rw [Algebra.algebraMap_eq_smul_one,transpose_smul,transpose_one,smul_mulVec,one_mulVec,
      mulVec_smul,hv,smul_zero]

theorem definite (hg : Generates A T) (hr : ∀ i, 0 < r i)
    (hc : C.PosSemidef) (hn : C ≠ 0) (hd : (e • C - action A T r C).PosSemidef) :
    C.PosDef := by
  have he := invariant hc hr hd
  have all := hg (stable C) (fun v hv => (he v hv).1) (fun i v hv => (he v hv).2 i)
  have hz (v : κ → ℝ) (hv : C *ᵥ v = 0) : v = 0 := by
    by_contra h
    apply hn
    apply ext_of_mulVec_single
    intro i
    rw [zero_mulVec]
    have hi := all (vecMulVec v (Pi.single i 1)) v hv
    rw [transpose_vecMulVec] at hi
    have hx : vecMulVec (Pi.single i 1) v *ᵥ v = (v ⬝ᵥ v) • (Pi.single i 1) := by
      rw [vecMulVec_mulVec]
      ext j
      simp [mul_comm]
    rw [hx,mulVec_smul] at hi
    exact (smul_eq_zero.mp hi).resolve_left (mt dotProduct_self_eq_zero.mp h)
  apply hc.posDef_iff_mulVec_injective.mpr
  intro v w hw
  exact sub_eq_zero.mp (hz _ (by rw [mulVec_sub,hw,sub_self]))

end Cedar
end Plaquette
