module

public import Plaquette.SwellDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Shifting the absolutely summable endpoint corrections extracts exactly K times the theta sum. -/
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

def endTerm (b : Bool) (K : ℝ) (j : ℤ) :=
  (((j:ℝ)+1)*K - assignment b j) * single K j

theorem end_price (b : Bool) (hK : 0 < K) (j : ℤ) :
    |endTerm b K j| ≤ (2*K+4) * (PairLimit.weighted K j + single K j) := by
  have hu : |(j:ℝ)+1| ≤ 2*((j:ℝ)^2+1) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((j:ℝ)-1/2),sq_nonneg ((j:ℝ)+1/2)]
  have hv : |assignment b j| ≤ 4*((j:ℝ)^2+1) := by
    rw [assignment,abs_le]
    split
    · unfold c
      constructor <;> nlinarith [sq_nonneg ((j:ℝ)-1),sq_nonneg ((j:ℝ)+1)]
    constructor <;> nlinarith [sq_nonneg (j:ℝ)]
  rw [endTerm,abs_mul,abs_of_pos (single_pos _ _),PairLimit.weighted]
  have ht := (abs_sub (((j:ℝ)+1) * K) (assignment b j))
  rw [abs_mul,abs_of_pos hK] at ht
  refine (mul_le_mul_of_nonneg_right (ht.trans (add_le_add
    (mul_le_mul_of_nonneg_right hu hK.le) hv)) (single_pos K j).le).trans_eq ?_
  ring

theorem end_sum (b : Bool) (hK : 0 < K) : Summable (endTerm b K) :=
  Summable.of_norm_bounded (((PairLimit.weighted_sum hK).add (single_sum hK)).mul_left (2*K+4))
    (fun j => by rw [Real.norm_eq_abs];exact end_price b hK j)

theorem corrected_sum (b : Bool) (hK : 0 < K) : HasSum (corrected b K) (K * theta K) := by
  have ht := (end_sum b hK).hasSum
  have hh := (((Equiv.subRight (1:ℤ)).hasSum_iff.mpr ht).sub ht).add
    ((single_sum hK).hasSum.mul_left K)
  rw [sub_self,zero_add] at hh
  apply hh.congr_fun
  intro j
  change corrected b K j = (endTerm b K (j-1) - endTerm b K j) + K * single K j
  rw [corrected,step,endTerm,endTerm,Int.cast_sub,Int.cast_one]
  ring

end Horizon
end Plaquette
