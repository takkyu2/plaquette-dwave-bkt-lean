module

public import Plaquette.RegionPay
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Explicit positive smallness condition, uniform in the size of the active set. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Beads.Region
open Matrix NormedSpace Tensor Plaquette.Lattice Filter Topology
open scoped Matrix.Norms.L2Operator

variable {V E κ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
  {A : Finset V} {s : E → Finset V} {d : ℕ} {M N g β : ℝ}

open Control

def remainder (d : ℕ) (M : ℝ) :=
  thirdCost (2*d) M ((d+1:ℝ)*M) + (d+1:ℝ)*fee d M

def variation (d : ℕ) (M : ℝ) := d*(2*M)+d*fee d M

def bound (d : ℕ) (M : ℝ) := 1 + 48*M*((2*d:ℕ):ℝ) + variation d M + remainder d M + 2*(d+1:ℝ)*M

def cap (d : ℕ) (M : ℝ) := Local.gap / bound d M

theorem fee_pos {M : ℝ} (d : ℕ) (hm : 0 ≤ M) : 0 ≤ fee d M := by unfold fee; positivity

theorem rem_nn (d : ℕ) (hm : 0 ≤ M) : 0 ≤ remainder d M := by
  have hh := fee_pos d hm
  unfold remainder thirdCost
  positivity

theorem var_nn (d : ℕ) (hm : 0 ≤ M) : 0 ≤ variation d M := by
  have hh := fee_pos d hm
  unfold variation
  positivity

theorem bound_pos (d : ℕ) (hm : 0 ≤ M) : 0 < bound d M := by
  have := rem_nn d hm
  have := var_nn d hm
  unfold bound
  positivity

theorem cap_pos (d : ℕ) (hm : 0 ≤ M) : 0 < cap d M := by
  have := bound_pos d hm
  unfold cap Local.gap
  positivity

structure Small (d : ℕ) (M g : ℝ) : Prop where
  pos : 0 ≤ g
  size : 48*M*((2*d:ℕ):ℝ)*g ≤ 1
  high : g * variation d M ≤ Local.gap
  tail : g * remainder d M ≤ 1
  cost : 2*((d+1:ℝ)*M)*g ≤ 1

theorem small (hm : 0 ≤ M) (hg : 0 ≤ g) (hc : g ≤ cap d M) : Small d M g := by
  have ha := (le_div_iff₀ (bound_pos d hm)).mp hc
  have hv := mul_nonneg hg (var_nn d hm)
  have hr := mul_nonneg hg (rem_nn d hm)
  have hi : 0 ≤ g * (48*M*((2*d:ℕ):ℝ)) := by positivity
  have hj : 0 ≤ g * (2*(d+1:ℝ)*M) := by positivity
  have hk : Local.gap ≤ 1 := by norm_num [Local.gap]
  unfold bound at ha
  exact ⟨hg,by linarith,by linarith,by linarith,by linarith⟩

end Beads.Region
end Plaquette
