module

public import Plaquette.MolAtoms
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Each oriented list of ten links and seven potentials, coefficient by coefficient. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Molecule (Atom core pm offset)

abbrev LinkKey := (Fin 4 × Bool) ⊕ Bool

section
variable {A : Type} [AddCommGroup A] [Module ℝ A]

def readLink (X : Fin 7 → Fin 7 → A) (s : Bool) (c : Link Atom) :=
  c.2.2 • X ((face s).symm c.1) ((face s).symm c.2.1)

theorem links (s : Bool) (d t : ℝ) (X : Fin 7 → Fin 7 → A) :
    (∑ k : LinkKey, readLink X s (core d t s k)) =
      (X 0 4 + X 1 4 + (X 2 5 + X 3 5)) +
      t • (X 0 6 + X 1 6 + (X 2 6 + X 3 6)) + d • (X 0 1 - X 2 3) := by
  cases s <;>
    norm_num [LinkKey,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
      Fin.sum_univ_succ,readLink,core,Molecule.B,pm,Molecule.endpt,face] <;> module

theorem potentials (s : Bool) (μ α : ℝ) (X : Fin 7 → A) :
    ∑ k, (pm s * offset μ α (face s k)) • X k =
      μ • (X 0 + X 1 - (X 2 + X 3)) + α • (X 4 - X 5) := by
  cases s <;>
    norm_num [Fin.sum_univ_succ,offset,pm,face,Molecule.B] <;> module

end

end Mol
end Plaquette
