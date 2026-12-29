module

public import Plaquette.GrowMeter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Zeroth and second moments at a running width. The width can vary with the box, without changing the model. -/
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

variable {f : Winding → ℝ} {F G : ℝ}

theorem mass_self (hK : 0 < K) (x : Site n) : mass K x x = theta K ^ 2 := by
  simp_rw [mass,profile,all_pairs,wind_self]
  exact (shape_sum hK).tsum_eq

theorem response (hK : 0 < K) (x : Site n) (i : Bool) :
    HasSum (fun w => square i w * profile K x x w) (variance K * theta K ^ 2) := by
  have hh := (profile_weight hK x x i).hasSum
  convert hh using 1
  simp_rw [profile,sum_square,wind_self,(square_sum hK i).tsum_eq]
  rw [variance]
  have := theta_pos hK
  field_simp

theorem Close.weighted (h : Close p M 1 ε K x x f) (hK : 0 < K)
    (hs : HasSum (fun w => square i w * f w) G) :
    |G - variance K * theta K ^ 2| ≤
      deviation ε (leak p n) * (variance K * theta K ^ 2) + fee2 p M 1 n i := by
  have hp := response hK x i
  refine integrate ?_ (hs.sub hp) ((hp.mul_left _).add (toll_weight _ _ _ _).hasSum)
  intro w
  have hh := h w
  rw [gain_self,one_mul,one_mul,one_mul] at hh
  have hsq : 0 ≤ square i w := sq_nonneg _
  rw [← mul_sub,abs_mul,abs_of_nonneg hsq,mul_left_comm
    (deviation ε (leak p n)),← mul_add]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem Close.plain (h : Close p M 1 ε K x x f) (hK : 0 < K) (hs : HasSum f F) :
    |F - theta K ^ 2| ≤ deviation ε (leak p n) * theta K ^ 2 + total p M 1 n := by
  simpa only [gain_self,mass_self hK,one_mul] using h.mass_error hK hs

theorem total_zero (p M α : ℝ) : Tendsto (total p M α) atTop (𝓝 0) :=
  disappears _ _

theorem fee2_zero (p M α : ℝ) (i : Bool) : Tendsto (fun n => fee2 p M α n i) atTop (𝓝 0) :=
  fades _ _ _

end Horizon
end Plaquette
