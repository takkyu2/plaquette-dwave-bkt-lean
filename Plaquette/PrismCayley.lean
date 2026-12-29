module

public import Plaquette.PrismColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Two steps of the alternating direction solve, using exact one-molecule resolvents. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

variable {K : Op Orb} (p : Clean K) {a : ℝ} (ha : 0 < a) {v w : Vec} {r : ℝ}
include p ha

theorem size_inverse (v : Vec) (h : Size v (a*r)) : Size (R p ha *ᵥ v) r := by
  apply estimate p ha
  rw [mulVec_mulVec,right,one_mulVec]
  exact h

theorem compare (v w : Vec) (h : Size (raise K a *ᵥ v - w) (a*r)) :
    Size (v - R p ha *ᵥ w) r := by
  apply estimate p ha
  rw [mulVec_sub,mulVec_mulVec,right,one_mulVec]
  exact h

theorem transform_size (h : Size v r) : Size (transform p ha *ᵥ v) r := by
  have e := lower p (a:=a) (R p ha *ᵥ v)
  rw [mulVec_mulVec,right,one_mulVec] at e
  rw [Size,transform_eq,sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,dotProduct_comm v (R p ha *ᵥ v)]
  unfold Size at h
  linarith only [h,mul_le_mul_of_nonneg_left e ha.le]

omit p ha in
theorem size_update (x y u z : Vec) {a b r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (c : 0 ≤ a) (h : Size (x-y) r) (k : Size (u-z) t)
    (br : r + a*t ≤ b) : Size (x - a • u - (y - a • z)) b := by
  rw [show x - a • u - (y - a • z) = (x-y) - a • (u-z) by module]
  exact (h.sub (k.scale a) hr (mul_nonneg c ht)).mono
    (add_nonneg hr (mul_nonneg c ht)) br

namespace Clean
omit ha
def RA (p : Clean K) := R p (a:=0.0192) (by norm_num)
def TA (p : Clean K) := transform p (a:=0.0192) (by norm_num)
def RB (p : Clean K) := R p (a:=0.81) (by norm_num)
def TB (p : Clean K) := transform p (a:=0.81) (by norm_num)
def both (p : Clean K) := p.TB * p.TA

theorem ta (v : Vec) : p.TA *ᵥ v = v - (0.0384:ℝ) • (p.RA *ᵥ v) := by
  unfold TA RA
  rw [transform_eq]
  norm_num

theorem tb (v : Vec) : p.TB *ᵥ v = v - (1.62:ℝ) • (p.RB *ᵥ v) := by
  unfold TB RB
  rw [transform_eq]
  norm_num

theorem first_size (h : Size v 2) : Size (p.RA *ᵥ v) 105 := by
  exact size_inverse p _ _ (h.mono (by norm_num) (by norm_num))

theorem first_rem (h : Size v 2) : Size (p.TA *ᵥ v) 2 := transform_size p _ h

theorem second_size (h : Size v 2) : Size (p.RB *ᵥ (p.TA *ᵥ v)) 3 := by
  apply size_inverse p
  exact (p.first_rem h).mono (by norm_num) (by norm_num)

theorem second_rem (h : Size v 2) : Size (p.both *ᵥ v) 2 := by
  rw [both,← mulVec_mulVec]
  exact transform_size p _ (p.first_rem h)
end Clean

end Prism

end Seven
end Plaquette
