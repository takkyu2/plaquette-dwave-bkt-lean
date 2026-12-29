module

public import Plaquette.RayLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! From the four plane values and an eight-label norm bound to the finite-volume stiffness scale. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Surface.Phase Filter Topology
namespace Layer

open Flow (length length_pos)
variable (a : Fin n) (b : Cycle d)




variable {u : ℝ} (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

def CascadeBound (g β : ℝ) (N : ℕ) :=
  ∀ᶠ j in atTop, size (cascade a d 64 g N j *ᵥ base a b g β 64 N j) ≤ 920 * thermalZ hd hn g β

theorem full_overlap (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) (hu : 0 < u)
    (h : Plates (responseQ hd hn g β N) a u) (hc : CascadeBound a b hd hn g β N) :
    ∀ᶠ j in atTop, Overlap (beam a d 64 g N j false) (beam a d 64 g N j true)
      (base a b g β 64 N j) u (sameSide a b hd hn g β N) (thermalZ hd hn g β) := by
  let p := sameSide a b hd hn g β N
  let z := thermalZ hd hn g β
  have hz : 0 < z := thermalZ_pos _ _ _ _
  have hx := (base_norm a b hd hn he hg hβ).eventually
    (gt_mem_nhds (show z < 2*z by linarith only [hz]))
  have hm (c) : ∀ᶠ j in atTop, size (beam a d 64 g N j c *ᵥ base a b g β 64 N j) < (p+0.0001)*z := by
    refine (beam_norm a b hd hn he hg hβ c).eventually (gt_mem_nhds (show _ < (p+0.0001)*z from ?_))
    exact mul_lt_mul_of_pos_right (lt_of_le_of_lt
      (h.flat _ _ (lhs b false) (lhs b true)) (by unfold p sameSide; linarith)) hz
  have hgap : ∀ᶠ j in atTop, size (gap a d 64 g N j *ᵥ base a b g β 64 N j) < 0.0256*u^2*z := by
    refine (gap_norm a b hd hn he hg hβ).eventually (gt_mem_nhds (show _ < 0.0256*u^2*z from ?_))
    exact mul_lt_mul_of_pos_right ((h.gap _ _ _ _).trans_lt
      (mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hu))) hz
  have hl := (pair_value a b hd hn he hg hβ).eventually
    (lt_mem_nhds (show (p-0.0001)*z < p*z from
      mul_lt_mul_of_pos_right (by linarith) hz))
  filter_upwards [hx,hm false,hm true,hgap,hc,hl] with j hj hf ht hd' hq hp
  exact ⟨le_of_lt hj,hf.le,ht.le,hd'.le,hq,le_of_lt hp⟩

theorem seam_force (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (ht : Train g β N) (hpos : 0 < u) (hcap : u ≤ 0.001)
    (hχ : chi 64 N g / (length d)^(n-1) ≤ 0.000011*u^2)
    (h : Plates (responseQ hd hn g β N) a u) (hc : CascadeBound a b hd hn g β N) :
    0.00041^2 ≤ β * Mirror.response β (Z (squares 64 tuned g) g β a b) * (4*u)^2 := by
  refine stiffness_cost a b hd hn he hg ht.le hb (by positivity) ?_
  have hv := full_overlap a b hd hn he hg ht.le hpos h hc
  have hf := h.flat (lhs b false) (lhs b true) (lhs b false) (lhs b false)
  rw [(regular hd hn g β N).self] at hf
  have hp : sameSide a b hd hn g β N ≤ 1 := by
    unfold sameSide
    linarith only [hf,plane_ceiling hd hn hg hi ht.many ht.fit a (lhs b false)]
  filter_upwards [hv,eventually_gt_atTop (0:ℕ)] with j hj hj'
  exact Phase.force (beam_bridge a b g β 64 N j)
    (beam_charges a hg (by decide) ht.pos hj' hχ) hj
    hpos hcap (h.near _ _) hp (thermalZ_pos _ _ _ _)
end Layer


end Crystal
end Plaquette
