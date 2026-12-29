module

public import Plaquette.Twig

/-! Symmetry of the open slab in the same molecular coordinates. -/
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

theorem sym_bus (v w : Station I) (ξ ζ : ℝ) : (bus v w ξ ζ)ᵀ = bus v w ξ ζ := by
  simp only [bus,conduit,channel,transpose_sum,transpose_smul,corr_symm]

theorem sym_pocket (S : Solid n) (v : Station I) (g p : ℝ) :
    (pocket S g v p)ᵀ = pocket S g v p := by
  have hn (i : I) : (number i)ᵀ = number i := diagonal_transpose _
  simp only [pocket,structure_core,repel,band,countAt,conduit,channel,
    transpose_sum,transpose_smul,transpose_add,transpose_sub,corr_symm,hub_symm,hn]

theorem sym_strip (S : Solid n) (g : ℝ) (a : Fin n) (b : Cycle d) :
    (Fold.slab S g a b).IsSymm := by
  simp only [IsSymm,Fold.slab,vertical,ladder,transversePart,lateral,here,
    transpose_sum,transpose_smul,transpose_add,transpose_sub,sym_bus,sym_pocket,transpose_one]

theorem sym_actual (S : Solid n) (g : ℝ) (d : ℕ) : (actual S g d).IsSymm := by
  rw [complete]
  simp only [IsSymm,pace,localPart,transpose_sub,transpose_sum,transpose_smul,sym_bus,sym_pocket]

end Fold
end Dimer
end Mol
end Plaquette
