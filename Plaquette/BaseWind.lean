module

public import Plaquette.WindTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The physical free-energy curvature controls the cosine defect of the full electronic vacuum. -/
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

variable (a : Fin n) (b : Cycle d)


def panel (g β : ℝ) (M N : ℕ) :=
  panelAt a b (displacement n d M) g β M N

def base (g β : ℝ) (M N j : ℕ) := (panel a b g β M N).vacuum (reel N) j

def twistAverage (g β : ℝ) (M N : ℕ) (x : ℝ) (j : ℕ) :=
  base a b g β M N j ⬝ᵥ (cs x (countNear _ N j)*base a b g β M N j)

theorem at_origin (g β : ℝ) (M N j : ℕ) :
    twistAverage a b g β M N 0 j = size (base a b g β M N j) := by
  have he (I : Type) (f v : I → ℝ) : cs 0 f * v = v := by ext; simp [cs]
  rw [twistAverage,he]; rfl

variable (hd : 0 < d) (hn : M + 2*n ≤ 70)

def thermalZ (g β : ℝ) := Time.partition ((network hd hn).ham g) β

theorem thermalZ_pos (g β : ℝ) : 0 < thermalZ hd hn g β :=
  Time.positive ((network hd hn).ham_sym g) _

theorem base_norm (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) :
    Tendsto (fun j => size (base a b g β M N j)) atTop (𝓝 (thermalZ hd hn g β)) := by
  let e := port (layout a (Tile M) b) (alternate d (stripe a (Tile M)))
  have ht := route_blank _ e.traceR (rate_network a b hd hn he hg hβ) (reel N)
  rw [blank_thermal] at ht
  rw [thermalZ,ht]
  exact Slice.vacuum_limit _ _ _ (wall_graded _ _ _ _ _)

theorem displaced (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) :
    thermalZ hd hn g β =
      Real.exp (-β*displacement n d M) * (Z (squares M tuned g) g β a b 0).re := by
  refine tendsto_nhds_unique (base_norm a b hd hn he hg hβ) ?_
  exact (panel_limit a b he hg hβ M (displacement n d M) 0).congr'
    (Eventually.of_forall fun j => at_origin a b g β M N j)

theorem stiffness_cost [NeZero M] (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β)
    (hb : 0 < β) {x c : ℝ} (hx : 0 < x)
    (hf : ∀ᶠ j in atTop, c * thermalZ hd hn g β < 2 *
      (size (base a b g β M N j) - twistAverage a b g β M N x j)) :
    c ≤ β * Mirror.response β (Z (squares M tuned g) g β a b) * x^2 := by
  have ht := ((base_norm a b hd hn he hg hβ).sub
    (panel_limit a b he hg hβ M (displacement n d M) x)).const_mul 2
  have hu := ge_of_tendsto ht (hf.mono fun _ hj => hj.le)
  apply le_of_mul_le_mul_right _ (thermalZ_pos hd hn g β)
  refine hu.trans ?_
  rw [displaced a b hd hn he hg hβ]
  linarith only [mul_le_mul_of_nonneg_left ((crystal_response (M := M) he tuned hg hb a b).finite_diff x hx)
    (Real.exp_pos (-β*displacement n d M)).le]
end Layer


end Crystal
end Plaquette
