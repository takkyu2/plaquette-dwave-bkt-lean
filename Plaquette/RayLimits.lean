module

public import Plaquette.OuterRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Continuum values of the four matrix elements of the two boundary pair operators. -/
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




def gap (a : Fin n) (d M : ℕ) (g : ℝ) (N j : ℕ) :=
  beam a d M g N j false - beam a d M g N j true

def cascade (a : Fin n) (d M : ℕ) (g : ℝ) (N j : ℕ) :=
  beam a d M g N j false * beam a d M g N j true

variable (hd : 0 < d) (hn : M + 2*n ≤ 70)

theorem beam_norm (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) (c : Bool) :
    Tendsto (fun j => size (beam a d M g N j c *ᵥ base a b g β M N j)) atTop
      (𝓝 (cov (responseQ hd hn g β N) (plane a (lhs b c)) (plane a (rhs b c)) *
        thermalZ hd hn g β)) :=
  (cov_limit a b hd hn he hg hβ _ _).congr' (Eventually.of_forall fun j =>
    (beam_active a b hg β M N j c).across (plane_step a b (bank d c)))

theorem gap_norm (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) :
    Tendsto (fun j => size (gap a d M g N j *ᵥ base a b g β M N j)) atTop
      (𝓝 (cov (responseQ hd hn g β N)
        (plane a (lhs b false)-plane a (lhs b true)) (plane a (rhs b false)-plane a (rhs b true)) *
        thermalZ hd hn g β)) :=
  (cov_limit a b hd hn he hg hβ _ _).congr' (Eventually.of_forall fun j =>
    ((beam_active a b hg β M N j false).sub (beam_active a b hg β M N j true)).across
      ((plane_step a b (bank d false)).sub (plane_step a b (bank d true))))

def sameSide (g β : ℝ) (N : ℕ) :=
  cov (responseQ hd hn g β N) (plane a (lhs b false)) (plane a (lhs b true))

theorem pair_value (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) :
    Tendsto (fun j => base a b g β M N j ⬝ᵥ (cascade a d M g N j *ᵥ base a b g β M N j)) atTop
      (𝓝 (sameSide a b hd hn g β N * thermalZ hd hn g β)) :=
  (cov_limit a b hd hn he hg hβ _ _).congr' (Eventually.of_forall fun j =>
    (beam_active a b hg β M N j false).along (beam_active a b hg β M N j true)
      (plane_step a b _).2.1 (plane_step a b _).2.1 (rays_commute _ _ _ _ _))
end Layer


end Crystal
end Plaquette
