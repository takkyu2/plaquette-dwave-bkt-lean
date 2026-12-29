module

public import Plaquette.GrowMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Comparison of a shifted Gaussian with the two adjacent unshifted values by the tangent-line bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

def bell (K x : ℝ) := Real.exp (-x^2/(2*K))
def displaced (K z : ℝ) (j : ℤ) := bell K ((j:ℝ)+z)

theorem tangent (K x y : ℝ) :
    (1+(x^2-y^2)/(2*K))*bell K x ≤ bell K y := by
  rw [add_comm]
  refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
  simp only [bell,← Real.exp_add]
  congr 1
  ring

theorem mean_low (hK : 1000 ≤ K) (hz : |z| ≤ 1) (j : ℤ) :
    (1999/1000:ℝ)*single K j ≤ displaced K z j + displaced K z (-j) := by
  have hp : z^2 ≤ 1 := by simpa using sq_le_sq.mpr (hz.trans (le_abs_self _))
  have hd : z^2/K ≤ 1/1000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  unfold displaced
  rw [Int.cast_neg]
  refine le_trans ?_ (add_le_add (tangent K j (j+z)) (tangent K j (-(j:ℝ)+z)))
  rw [← add_mul,show single K j = bell K j from rfl]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  convert (show 1999/1000 ≤ 2-z^2/K by linarith) using 1
  ring

theorem mean_high (hK : 1000 ≤ K) (hz : 0 ≤ z) (hz' : z ≤ 1) (j : ℤ) :
    999/1000 * displaced K z j ≤ (1-z) * single K j + z*single K (j+1) := by
  have h : z*(1-z)/(2*K) ≤ 1/1000 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold displaced
  rw [show single K j=bell K j from rfl,show single K (j+1)=bell K ((j:ℝ)+1) by
    simp [single,bell]]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (tangent K (j+z) j) (sub_nonneg.mpr hz'))
    (mul_le_mul_of_nonneg_left (tangent K (j+z) (j+1)) hz))
  rw [← mul_assoc,← mul_assoc z,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  convert (show 999/1000 ≤ 1-z*(1-z)/(2*K) by linarith) using 1
  ring

end Horizon
end Plaquette
