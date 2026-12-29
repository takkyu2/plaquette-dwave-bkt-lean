module

public import Plaquette.SineCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Convert the small one-sided CAR costs into the bounds required for the two-face identity. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]


def Fee (T : Sq I) (k : ℝ) :=
  ∀ x, size (Tᵀ *ᵥ x) - size (T *ᵥ x) ≤ k*size x

variable {r j x : I → ℝ} {S T : Sq I} {u p z k : ℝ}

theorem Fee.relax {e : ℝ} (h : Fee T k) (hk : k ≤ e) : Fee T e :=
  fun y => (h y).trans (mul_le_mul_of_nonneg_right hk (size_pos _))

theorem Fee.combine (h : Fee T k) (hs : Fee S k) (hc : Commute S Tᵀ) (x : I → ℝ) :
    size ((T*S)ᵀ *ᵥ x) ≤ size ((T*S) *ᵥ x) + k*(size (Tᵀ *ᵥ x) + size (S *ᵥ x)) := by
  have ha := hs (Tᵀ *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec x S Tᵀ,hc.eq] at ha
  have hb := h (S *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec] at hb
  rw [transpose_mul]
  linarith only [ha,hb]

structure Charges (T S : Sq I) (u : ℝ) : Prop where
  left : Fee T (0.000011*u^2)
  right : Fee S (0.000011*u^2)
  both : Fee (T-S) (0.000022*u^2)
  swap : Commute S Tᵀ

structure Overlap (T S : Sq I) (x : I → ℝ) (u p z : ℝ) : Prop where
  base : size x ≤ 2*z
  front : size (T *ᵥ x) ≤ (p+0.0001)*z
  back : size (S *ᵥ x) ≤ (p+0.0001)*z
  gap : size ((T-S) *ᵥ x) ≤ 0.0256*u^2*z
  pair : size ((T*S) *ᵥ x) ≤ 920*z
  lower : (p-0.0001)*z ≤ x ⬝ᵥ ((T*S) *ᵥ x)

theorem swap_cap (hu : 0 < u) (hi : u ≤ 0.001) (hp : 0.0288 ≤ p) (hz : 0 < z)
    (hf : Fee T (0.000011*u^2)) (ha : size x ≤ 2*z) (ht : size (T *ᵥ x) ≤ (p+0.0001)*z) :
    Small (Tᵀ *ᵥ x) (Real.sqrt (1.01*p)) z := by
  rw [Small,Real.sq_sqrt (by linarith only [hp])]
  linarith only [ht,hf x,mul_le_mul_of_nonneg_left ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hi 2) hz.le,
    mul_le_mul_of_nonneg_right hp hz.le,hz]

theorem control (hu : 0 < u) (hi : u ≤ 0.001) (hp : 0.0288 ≤ p) (hz : 0 < z)
    (h : Charges T S u) (o : Overlap T S x u p z) :
    Control T S x (Real.sqrt (1.01*p)) (0.162*u) z := by
  refine ⟨?_,swap_cap hu hi hp hz h.right o.base o.back,
    swap_cap hu hi hp hz h.left o.base o.front,?_,?_⟩
  · rw [Small,Real.sq_sqrt (by linarith only [hp])]
    linarith only [o.back,mul_le_mul_of_nonneg_right hp hz.le,hz]
  · unfold Small
    linarith only [o.gap,mul_nonneg (sq_nonneg u) hz.le]
  · unfold Small
    linarith only [o.gap,h.both x,mul_le_mul_of_nonneg_left o.base (sq_nonneg u),
      mul_nonneg (sq_nonneg u) hz.le]

theorem force (h : Bridge r j x T S) (hc : Charges T S u) (o : Overlap T S x u p z)
    (hu : 0 < u) (hi : u ≤ 0.001) (hp : 0.0288 ≤ p) (hp' : p ≤ 1) (hz : 0 < z) :
    0.00041^2*z < 2*(size x - x ⬝ᵥ (cs (4*u) j*x)) := by
  have hv := control hu hi hp hz hc o
  refine h.winding hu hi hp hz hv ?_ o.lower
  have he := hv.three
  rw [Small,Real.sq_sqrt (by linarith only [hp])] at he
  have ht : size (Tᵀ *ᵥ x) + size (S *ᵥ x) ≤ 3*z := by
    linarith only [he,o.back,mul_le_mul_of_nonneg_right hp' hz.le,hz]
  unfold Small
  linarith only [hc.left.combine hc.right hc.swap x,o.pair,mul_le_mul_of_nonneg_left ht (sq_nonneg u),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hi 2) hz.le,hz]

end Phase

end Surface
end Plaquette
