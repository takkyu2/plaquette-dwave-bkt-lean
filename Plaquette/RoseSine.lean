module

public import Plaquette.RoseSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact bounded-angle identity for a skew surface operator. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Filter Topology
open Phase (sn cs size)
variable {I : Type} [Fintype I] {j : I → ℝ} {A B X Y : Sq I}

omit [Fintype I] in
theorem Spin.shift (h : Spin j A B) (i k : I) (ha : A i k ≠ 0) : (j i - j k)^2 = 1 := by
  apply mul_right_cancel₀ ha
  rw [sq,mul_assoc,h.1 i k,h.2 i k,one_mul]

theorem Spin.sine (h : Spin j A B) (t : ℝ) (x : I → ℝ) :
    A *ᵥ (sn t j*x) = Real.cos t • (sn t j * (A *ᵥ x)) -
      Real.sin t • (cs t j * (B *ᵥ x)) := by
  funext i
  simp only [sn,cs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Pi.mul_apply,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← h.1 i k]
  by_cases ha : A i k = 0
  · simp [ha]
  have hs : Real.sin (t*j k) =
      Real.cos t * Real.sin (t*j i) + Real.sin t * (Real.cos (t*j i) * -(j i - j k)) := by
    simpa using Phase.translated (j i) (-(j i - j k)) t (by rw [neg_sq]; exact h.shift i k ha)
  rw [hs]; ring

theorem Spin.dot (h : Spin j A (-B)) (ha : Aᵀ = -A) (t : ℝ) (x : I → ℝ) :
    Real.sin t * ((cs t j*x) ⬝ᵥ (B *ᵥ x)) =
      -(1+Real.cos t) * ((sn t j*x) ⬝ᵥ (A *ᵥ x)) := by
  have hh := turn A x (sn t j*x)
  rw [ha,neg_mulVec,neg_dotProduct,dotProduct_comm (A *ᵥ x),h.sine,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,neg_mulVec,mul_neg,dotProduct_neg,
    ← Phase.mul_dot,← Phase.mul_dot,smul_eq_mul,smul_eq_mul] at hh
  linarith only [hh]

end Rose
end Surface
end Plaquette
