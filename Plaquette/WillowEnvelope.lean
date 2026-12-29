module

public import Plaquette.GleamSquareCost
public import Plaquette.FrostLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Bounds for the two real thermodynamic limits inferior and superior. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Willow
open Crystal Mol.Dimer Filter Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {n d : ℕ} {g β : ℝ}

theorem normalized {s y c C : ℝ} (hs : 0 < s) (hl : c*s ≤ y) (hu : y ≤ C*s) :
    c ≤ y/s ∧ y/s ≤ C := ⟨(le_div_iff₀ hs).mpr hl,(div_le_iff₀ hs).mpr hu⟩

theorem two_limits {c C : ℝ} {f : ℕ → ℝ} (h : ∀ᶠ i in atTop, c ≤ f i ∧ f i ≤ C) :
    c ≤ liminf f atTop ∧ liminf f atTop ≤ limsup f atTop ∧ limsup f atTop ≤ C := by
  have hl := h.mono fun _ hi => hi.1
  have hu := h.mono fun _ hi => hi.2
  have bl := isBoundedUnder_of_eventually_ge hl
  have bu := isBoundedUnder_of_eventually_le hu
  exact ⟨le_liminf_of_le bu.isCoboundedUnder_ge hl,liminf_le_limsup bu bl,
    limsup_le_of_le bl.isCoboundedUnder_le hu⟩

theorem upper_ground {g r C y : ℝ} {f : ℝ → ℝ}
    (hs : Tendsto f atTop (𝓝 y)) (hg : 0 < g)
    (hu : ∀ β, 0 < β → r ≤ β*g^2 → f β ≤ C) : y ≤ C := by
  apply le_of_tendsto hs
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (r/g^2)] with β hb hc
  exact hu β hb ((div_le_iff₀ (sq_pos_of_pos hg)).mp hc)

theorem square_upper (hn : 2 ≤ n) (hu : n ≤ 3) (hl : 10^25 ≤ d) (hg : 0 < g)
    (hb : 0 < β) (hc : (if n = 2 then Sheet.effort (d+1) else 1/200) ≤ β*g^2)
    (i : Fin n) (b : Cycle d) :
    Mirror.response β (Crystal.Z (squares 64 Local.tuned g) g β i b) ≤
      10^9*g^2*Flow.length d^(n-2) := by
  apply Gleam.square_response (by omega) (by omega) hg hb _ hn
  split at hc
  · linarith only [hc,Sheet.effort_one (d+1)]
  exact hc

end Willow
end Plaquette
