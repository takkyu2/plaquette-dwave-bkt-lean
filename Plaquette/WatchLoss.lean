module

public import Plaquette.WatchSine
public import Plaquette.WatchCascade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! A positive deficit at one test angle in the seam counting distribution. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


open Surface.Phase Filter Topology

open Crystal.Layer (plane lhs rhs Opposed cov face_match plane_step)
variable (S : Solid n) (a : Fin n) (b : Cycle d)

variable (h : Band n d g β) (w : Window N m δ β)
include h w


theorem beam_sizes :
    ∀ᶠ j in atTop, Sizes (beam S a d g δ N m j false) (beam S a d g δ N m j true)
      (base S a b g β δ N m j) (angle n d (β*g^2)) (Z S h.hd g β) m := by
  let u := angle n d (β*g^2)
  let z := Z S h.hd g β
  have hz : 0 < z := Z_pos _ _ _ _
  have hx := (base_limit S a b h w).eventually
    (gt_mem_nhds (show z < 2*z by linarith only [hz]))
  have hm (c) : ∀ᶠ j in atTop, size (beam S a d g δ N m j c *ᵥ base S a b g β δ N m j) < 2*z := by
    refine (beam_limit S a b h w c).eventually (gt_mem_nhds (show _ < 2*z from ?_))
    exact mul_lt_mul_of_pos_right ((covariance S h w a _ _).2.trans_lt (by norm_num)) hz
  have hd := (gap_limit S a b h w).eventually
    (gt_mem_nhds (show _ < (1/10^11)*u^2*z from
      mul_lt_mul_of_pos_right ((covariance_gap S h w a _ _ _ _).trans_lt
        (mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos h.turn))) hz))
  have hl := (pair_limit S a b h w).eventually
    (lt_mem_nhds (show 0.0006*z < _ from
      mul_lt_mul_of_pos_right ((by norm_num : (0.0006:ℝ) < 0.0007).trans_le
        (covariance S h w a _ _).1) hz))
  filter_upwards [hx,hm false,hm true,hd,cascade S a b h w,hl] with j hj hf ht hd' hq hp
  exact ⟨le_of_lt hj,hf.le,ht.le,le_of_lt hd',hq,le_of_lt hp⟩

def winding (g β δ : ℝ) (N m : ℕ) (θ : ℝ) (j : ℕ) :=
  base S a b g β δ N m j ⬝ᵥ (cs θ (crossingMark a d N m j)*base S a b g β δ N m j)

theorem deficit :
    ∀ᶠ j in atTop, error m^2 * Z S h.hd g β < 2 *
      (size (base S a b g β δ N m j) -
        winding S a b g β δ N m (4 * angle n d (β*g^2)) j) := by
  filter_upwards [beam_sizes S a b h w,eventually_gt_atTop (0:ℕ)] with j hs hj
  exact loss_at_angle h.turn h.thin (Z_pos S h.hd g β) (fees S a w h hj) hs
    (charged S a b g β δ N m j)

end Fold


end Dimer
end Mol
end Plaquette
