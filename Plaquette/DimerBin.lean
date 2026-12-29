module

public import Plaquette.OpticSlip
public import Plaquette.DimerEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Volume-independent shift of the full odd signal inside a bin. -/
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

namespace ArrayData
variable (A : ArrayData κ n d)


open Time Optic
variable [Nonempty κ] (F : A.net.Transfer) {g s : ℝ}

theorem strand_slip (hg : 0 ≤ g) (hi : g ≤ 1) (hs : 0 ≤ s) (hu : s ≤ 1/10^120)
    (x : Grid n d) (q k b : Bool) :
    Estimate (F.total g) s (1/10^109)
      (heat (F.total g) s * A.strand x q k b - A.strand x q k b * heat (F.total g) s) := by
  have hh := (stem_slip F hg hi hs hu (x,false) q k b).plus (stem_slip F hg hi hs hu (x,true) q k b)
  rw [strand,Matrix.mul_add,Matrix.add_mul,add_sub_add_comm]
  exact hh.mono (by norm_num)

end ArrayData

end Dimer
end Mol
end Plaquette
