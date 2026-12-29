module

public import Plaquette.JoinRay
public import Plaquette.PlatePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Finite reconstructed form and its polarization in the physical grand-canonical ensemble. -/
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


def lineSet (a : Fin n) (d M N : ℕ) := code (N := N) (extendSite (seats (d := d) a M) d)

def frame (M N : ℕ) (g β : ℝ) (j : ℕ) (f : Profile n d) :=
  snapshot (panel a b g β M N) (lineSet a d M N) j (f ∘ cells a b false) (f ∘ cells a b true)

variable (hd : 0 < d) (hn : M + 2*n ≤ 70)

theorem frame_limit (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) (f : Profile n d) :
    Tendsto (fun j => frame a b M N g β j f) atTop
      (𝓝 (responseQ hd hn g β N f * thermalZ hd hn g β)) := by
  have ht := snapshot_limit (panel a b g β M N) (lineSet a d M N)
    (wall_graded _ _ _ _ _) (code_odd _) (f ∘ cells a b false) (f ∘ cells a b true)
  have hZ := thermalZ_pos hd hn g β
  rw [responseQ,irForm,(positions_mounted a b M).physical_eq (rate_network a b hd hn he hg hβ)]
  rw [thermalZ] at hZ ⊢
  rw [mul_comm (Time.partition _ _),← div_div,div_mul_cancel₀ _ hZ.ne']
  exact ht

theorem cov_limit (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) (f v : Profile n d) :
    Tendsto (fun j => cov (frame a b M N g β j) f v) atTop
      (𝓝 (cov (responseQ hd hn g β N) f v * thermalZ hd hn g β)) := by
  have ht := ((frame_limit a b hd hn he hg hβ (f+v)).sub
    (frame_limit a b hd hn he hg hβ (f-v))).div_const 4
  rw [← sub_mul,← div_mul_eq_mul_div] at ht
  exact ht
end Layer


end Crystal
end Plaquette
