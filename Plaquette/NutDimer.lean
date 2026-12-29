module

public import Plaquette.NutCore

/-! The unique half-filled dimer ground state is annihilated by both spin ladders. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice Plum
open Mol.Cellar
namespace Dimer
open Crystal Mirror
set_option synthInstance.maxSize 4096

namespace Fold
open Surface
open Crystal (step)
variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Subalgebra ℝ (Op I)} {n d : ℕ} {g : ℝ} {a : Fin n} {b : Cycle d}

open Nut

theorem spin_bus (x y : Grid n d) (ξ ζ : ℝ) :
    Nut.Scalar (spinSites n d) (bus (stage x) (stage y) ξ ζ) :=
  Nut.Scalar.sum fun i _ => Nut.Scalar.sum fun j _ =>
    (spin_conduit (x,i) (y,j) ξ).scale _

theorem spin_invariant (S : Solid n) (g : ℝ) (d : ℕ) :
    Nut.Scalar (spinSites n d) (actual S g d) := by
  rw [complete]
  refine Nut.Scalar.sub (Nut.Scalar.sum fun x _ => ?_) (Nut.Scalar.sum fun _ _ =>
    Nut.Scalar.sum fun _ _ => (spin_bus _ _ _ _).scale _)
  exact (Nut.Scalar.sum fun i _ => spin_core (x,i) _ _ _).sub
    ((spin_conduit (x,false) (x,true) _).scale _)

theorem dimer_pure {U D μ t α r ξ ζ : ℝ} (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hd : 0 < d) (he : Even d) :
    Nut.Pure (spinSites n d) (h n d U D μ t α r ξ ζ g) := by
  refine ground_pure split_spins ?_ (dimer_ground hP hg hd he)
  obtain ⟨S,hs,_⟩ := hP.realize
  rw [← hs]
  exact spin_invariant S g d

end Fold
end Dimer
end Mol
end Plaquette
