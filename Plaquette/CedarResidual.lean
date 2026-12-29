module

public import Plaquette.CedarMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A maximizer on the cone has a positive residual orthogonal to it. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

open Filter Topology

theorem one_sided {p q : ℝ} (h : ∀ t : ℝ, 0 < t → 0 ≤ 2*t*p + t^2*q) : 0 ≤ p := by
  have ht : Tendsto (fun t : ℝ => 2*p+t*q) (𝓝[>] 0) (𝓝 (2*p+0*q)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul_const q)
  have he : 0 ≤ 2*p+0*q := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t hpos
    have h' : 0 < t := hpos
    apply nonneg_of_mul_nonneg_right _ h'
    linarith only [h t h']
  linarith

theorem residual (hs : (lift A T r).IsSymm) (hc : C.PosSemidef)
    (he : br C (action A T r C) = e * br C C)
    (hm : ∀ X : Sq κ, X.PosSemidef → br X (action A T r X) ≤ e * br X X) :
    (e • C - action A T r C).PosSemidef ∧ br C (e • C - action A T r C) = 0 := by
  have hs' := hc.isHermitian.isSymm
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg
    (herm ((hs'.smul e).sub (symm A T r hs'))) ?_,by rw [sub_br,smul_br,he,sub_self]⟩
  intro v
  rw [star_trivial,← br_rank]
  let Y := vecMulVec v v
  have hy : Y.PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
  apply one_sided (q := e * br Y Y - br Y (action A T r Y))
  intro t ht
  have h := hm _ (hc.add (hy.smul ht.le))
  rw [combine] at h
  change 0 ≤ 2*t*br Y (e • C - action A T r C) + _
  simp only [br_add,add_br,br_smul,smul_br,he,adjoint hs C Y,
    br_comm (action A T r C) Y,br_comm C Y] at h
  rw [sub_br,smul_br]
  linarith only [h]

end Cedar
end Plaquette
