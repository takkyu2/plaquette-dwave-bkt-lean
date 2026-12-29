module

public import Plaquette.CedarFaithful
public import Plaquette.CedarIdentity
public import Plaquette.CedarCenter
import Mathlib.Tactic.Linarith

/-! Uniqueness at the top, including arbitrary nonsymmetric real eigenmatrices. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

theorem equality (hs : (lift A T r).IsSymm) (hr : ∀ i, 0 < r i)
    (hc : C.PosDef) (he : action A T r C = e • C)
    {X : Sq κ} (hn : X ≠ 0) {u : ℝ} (hu : action A T r (X*C) = u • (X*C)) (hle : e ≤ u) :
    e = u ∧ ∀ i, T i * X = X * T i := by
  let q := fun i => r i * br C ((T i*X-X*T i)*C*(T i*X-X*T i)ᵀ)
  have hp (i : ι) (_ : i ∈ univ) : 0 ≤ q i :=
    mul_nonneg (hr i).le (strict hc _).1
  have h : 2*(e-u)*br C (X*C*Xᵀ) = ∑ i, q i := dissipation hs hc he hu
  have hz : 0 < br C (X*C*Xᵀ) :=
    lt_of_le_of_ne (strict hc X).1 (Ne.symm (mt (strict hc X).2 hn))
  have hk : e = u := by
    have hq : 0 ≤ 2*(e-u)*br C (X*C*Xᵀ) := by rw [h]; exact sum_nonneg hp
    linarith only [hle,nonneg_of_mul_nonneg_left hq hz]
  rw [hk,sub_self,mul_zero,zero_mul] at h
  refine ⟨hk,fun i => sub_eq_zero.mp ((strict hc _).2 ?_)⟩
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hp).mp h.symm i (mem_univ _))).resolve_left
    (hr i).ne'

theorem simple [Nonempty κ] (hs : (lift A T r).IsSymm) (hr : ∀ i, 0 < r i)
    (hg : Generates A T) (hc : C.PosDef) (he : action A T r C = e • C)
    {Y : Sq κ} (hn : Y ≠ 0) {u : ℝ} (hu : action A T r Y = u • Y) (hle : e ≤ u) :
    e = u ∧ ∃ z : ℝ, Y = z • C := by
  let X := Y*C⁻¹
  have hx : X*C = Y := by
    unfold X
    rw [mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hc.isUnit),mul_one]
  have hv : X ≠ 0 := fun h => hn (by rw [← hx,h,zero_mul])
  rw [← hx] at hu
  obtain ⟨hu',ht⟩ := equality hs hr hc he hv hu hle
  rw [defect A C X r ht,he,mul_smul_comm,hu',add_eq_left] at hu
  have ha : A * X = X * A := sub_eq_zero.mp (hc.isUnit.mul_left_inj.mp (hu.trans (zero_mul C).symm))
  obtain ⟨z,hz⟩ := scalar hg ha ht
  exact ⟨hu',z,by rw [← hx,hz,smul_mul_assoc,one_mul]⟩

end Cedar
end Plaquette
