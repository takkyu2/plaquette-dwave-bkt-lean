module

public import Plaquette.GroundMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The normalized ground projection as a positive linear form. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


open Filter Topology
variable [Nonempty κ] {H : Sq κ} (h : H.IsSymm)

def bottom : Sq κ →ₗ[ℝ] ℝ where
  toFun := groundMean h
  map_add' A B := by
    refine tendsto_nhds_unique (zero_temperature h _) ?_
    simp only [map_add]
    exact (zero_temperature h A).add (zero_temperature h B)
  map_smul' r A := by
    refine tendsto_nhds_unique (zero_temperature h _) ?_
    simp only [map_smul,RingHom.id_apply,smul_eq_mul]
    exact (zero_temperature h A).const_mul _

theorem bottom_law : Law (bottom h) where
  one := by
    refine tendsto_nhds_unique (zero_temperature h _) ?_
    simp only [fun β => (law h β).one]
    exact tendsto_const_nhds
  tr := by
    intro A
    refine tendsto_nhds_unique (zero_temperature h _) ?_
    simp only [fun β => (law h β).tr]
    exact zero_temperature h _
  pos := fun ha => ge_of_tendsto (zero_temperature h _) (Eventually.of_forall fun β =>
    (law h β).pos ha)

end Time

end Lattice
end Plaquette
