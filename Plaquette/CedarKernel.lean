module

public import Plaquette.Cedar
import Mathlib.Tactic.Linarith

/-! Boundary channels propagate the null space of a cone maximizer. -/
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
theorem invariant (hc : C.PosSemidef) (hr : ∀ i, 0 < r i)
    (hd : (e • C - action A T r C).PosSemidef) (v : κ → ℝ) (hv : C *ᵥ v = 0) :
    C *ᵥ (Aᵀ *ᵥ v) = 0 ∧ ∀ i, C *ᵥ ((T i)ᵀ *ᵥ v) = 0 := by
  let q := fun i => r i * ((T i)ᵀ *ᵥ v ⬝ᵥ C *ᵥ ((T i)ᵀ *ᵥ v))
  have hn (i : ι) (_ : i ∈ univ) : 0 ≤ q i := mul_nonneg (hr i).le (q_nonneg hc _)
  have hq : v ⬝ᵥ ((e • C - action A T r C) *ᵥ v) = -(∑ i, q i) := by
    have hz : v ᵥ* C = 0 := by rw [← mulVec_transpose,hc.isHermitian.isSymm.eq,hv]
    simp only [action,joint,sub_mulVec,smul_mulVec,hv,add_mulVec,← mulVec_mulVec,
      mulVec_zero,smul_zero,zero_add,zero_sub,dotProduct_neg,dotProduct_add,
      dotProduct_mulVec v C,hz,zero_dotProduct,sum_mulVec,dotProduct_sum,dotProduct_smul,
      dotProduct_mulVec v (T _),← mulVec_transpose,smul_eq_mul,q]
  have h := q_nonneg hd v
  rw [hq] at h
  have zero := le_antisymm (neg_nonneg.mp h) (sum_nonneg hn)
  have ht (i : ι) : C *ᵥ ((T i)ᵀ *ᵥ v) = 0 := by
    apply (q_zero hc _).mp
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp zero i (mem_univ _))).resolve_left
      (hr i).ne'
  refine ⟨?_,ht⟩
  have hz := (q_zero hd v).mp (hq.trans (by rw [zero,neg_zero]))
  simpa only [action,joint,sub_mulVec,smul_mulVec,hv,add_mulVec,← mulVec_mulVec,
    mulVec_zero,smul_zero,zero_add,zero_sub,sum_mulVec,ht,sum_const_zero,add_zero,
    neg_eq_zero] using hz

end Cedar
end Plaquette
