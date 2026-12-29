module

public import Plaquette.SkyRadius
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A bounded sequence on a fixed disk has one ultrafilter limit, pointwise on the whole disk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

/-- Agreement with a real trace on the diameter of the open disk. -/
def Ext (R : ℝ) (f : ℝ → ℂ) (F : ℂ → ℂ) :=
  DifferentiableOn ℂ F (disk R) ∧ ∀ t : ℝ, |t| < R → F t = f t

def Bound (R M : ℝ) (F : ℂ → ℂ) := ∀ z ∈ disk R, ‖F z‖ ≤ M

def Fit (R L B : ℝ) (F G : ℂ → ℂ) :=
  ∀ z ∈ disk R, ‖F 0‖ ≤ L * ‖F z‖ ∧ ‖F z‖ ≤ L * ‖F 0‖ ∧ ‖G z‖ ≤ B * ‖F z‖

def Pair (R L B : ℝ) (f g : ℝ → ℂ) :=
  ∃ F G, Ext R f F ∧ Ext R g G ∧ Fit R L B F G

def tail : Filter ℕ := (Ultrafilter.of (atTop:Filter ℕ) : Filter ℕ)
instance : NeBot tail := by unfold tail;infer_instance

theorem tail_le : tail ≤ atTop := Ultrafilter.of_le _

theorem point_limit (h : ∀ i, Bound R M (u i)) :
    ∃ F : ℂ → ℂ, ∀ z ∈ disk R, Tendsto (fun i => u i z) tail (𝓝 (F z)) := by
  have hh : ∀ z, ∃ a, z ∈ disk R → Tendsto (fun i => u i z) tail (𝓝 a) := by
    intro z
    by_cases hz : z ∈ disk R
    · let L := (Ultrafilter.of (atTop:Filter ℕ)).map (fun i => u i z)
      have hl : (L:Filter ℂ) ≤ 𝓟 (closedBall 0 M) := by
        apply le_principal_iff.mpr
        change {i | u i z ∈ closedBall (0:ℂ) M} ∈ tail
        exact Eventually.of_forall (fun i => mem_closedBall.mpr (by rw [dist_zero_right];exact h i z hz))
      obtain ⟨a,_,ha⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall _ _) L hl
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun he => False.elim (hz he)⟩
  choose F hf using hh
  exact ⟨F,hf⟩

theorem move {S : Set ℂ} (hd : DifferentiableOn ℂ F S) (hb : ∀ z ∈ S, ‖F z‖ ≤ M)
    (hr : 0 < r) (hs : Metric.ball x r ⊆ S) (hy : y ∈ Metric.ball x r) :
    dist (F y) (F x) ≤ 2*M/r * dist y x := by
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono hs) ?_ hy
  intro z hz
  rw [mem_closedBall,dist_eq_norm_sub,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb _ (hs hz)) (hb _ (hs (mem_ball_self hr))))

end Air
end Plaquette
