module

public import Plaquette.SwellShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Discrete summation by parts for the second moment. Bound each unit interval by its two endpoint weights. -/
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

def c (x : ℝ) := x*(x-1/2)
def step (K : ℝ) (j : ℤ) :=
  (j:ℝ)*K*(single K (j-1)-single K j)

theorem tangent₁ (hK : 0 < K) (j : ℤ) :
    ((j:ℝ)-1/2)*single K j ≤ K*(single K (j-1)-single K j) := by
  have ht := tangent K j ((j:ℝ)-1)
  have hh : single K (j-1) = bell K ((j:ℝ)-1) := by simp [single,bell]
  rw [hh,show single K j = bell K j from rfl]
  field_simp at ht
  linarith only [ht]

theorem tangent₂ (hK : 0 < K) (j : ℤ) :
    K*(single K (j-1)-single K j) ≤ ((j:ℝ)-1/2)*single K (j-1) := by
  have ht := tangent K ((j:ℝ)-1) j
  have hh : single K (j-1) = bell K ((j:ℝ)-1) := by simp [single,bell]
  rw [hh,show single K j = bell K j from rfl]
  field_simp at ht
  linarith only [ht]

theorem pos_step (hK : 0 < K) {j : ℤ} (hj : 0 ≤ j) :
    c j * single K j ≤ step K j ∧ step K j ≤ c j * single K (j-1) := by
  have hh : (0:ℝ) ≤ j := by exact_mod_cast hj
  unfold c step
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (tangent₁ hK j) hh,
    mul_le_mul_of_nonneg_left (tangent₂ hK j) hh]

theorem neg_step (hK : 0 < K) {j : ℤ} (hj : j ≤ 0) :
    c j * single K (j-1) ≤ step K j ∧ step K j ≤ c j * single K j := by
  have hh : (j:ℝ) ≤ 0 := by exact_mod_cast hj
  unfold c step
  constructor <;> linarith only [mul_le_mul_of_nonpos_left (tangent₁ hK j) hh,
    mul_le_mul_of_nonpos_left (tangent₂ hK j) hh]

end Horizon
end Plaquette
