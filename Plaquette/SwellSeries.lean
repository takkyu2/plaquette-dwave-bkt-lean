module

public import Plaquette.SwellShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A shifted one-dimensional theta sum is within two parts per thousand throughout the comparison regime. -/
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

def shift_range (K z : ℝ) := ∃ t, HasSum (displaced K z) t ∧
  999/1000*theta K ≤ t ∧ t ≤ 1002/1000*theta K

theorem plus (hK : 1000 ≤ K) (hz : 0 ≤ z) (hz' : z ≤ 1) : shift_range K z := by
  have hp : 0 < K := by linarith
  have ht := single_sum hp
  let f : ℤ → ℝ := fun j => (1-z)*single K j + z*single K (j+1)
  have hf : HasSum f (theta K) := by
    rw [show theta K = (1-z)*theta K + z*theta K by ring]
    exact (ht.hasSum.mul_left _).add (((Equiv.addRight (1:ℤ)).hasSum_iff.mpr ht.hasSum).mul_left _)
  have hs : Summable (displaced K z) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
      (hf.summable.mul_left (1000/999))
    intro j
    change displaced K z j ≤ 1000/999 * ((1-z)*single K j + z*single K (j+1))
    linarith only [mean_high hK hz hz' j]
  have hm := hasSum_le (mean_high hK hz hz') (hs.hasSum.mul_left _) hf
  have hn := hasSum_le (mean_low hK (abs_le.mpr ⟨by linarith,hz'⟩))
    (ht.hasSum.mul_left _) (hs.hasSum.add ((Equiv.neg ℤ).hasSum_iff.mpr hs.hasSum))
  change _ * theta K ≤ _ at hn
  exact ⟨_,hs.hasSum,by linarith [theta_pos hp],by linarith [theta_pos hp]⟩

theorem interval_shift (hK : 1000 ≤ K) (hz : |z| ≤ 1) : shift_range K z := by
  rcases le_total 0 z with h|h
  · exact plus hK h (le_abs_self z |>.trans hz)
  obtain ⟨t,ht,h₁,h₂⟩ := plus hK (neg_nonneg.mpr h) ((neg_le_abs _).trans hz)
  refine ⟨t,?_,h₁,h₂⟩
  apply ((Equiv.neg ℤ).hasSum_iff.mpr ht).congr_fun
  intro j
  symm
  change displaced K (-z) (-j) = displaced K z j
  rw [displaced,Int.cast_neg,← neg_add,bell,neg_sq]
  rfl

end Horizon
end Plaquette
