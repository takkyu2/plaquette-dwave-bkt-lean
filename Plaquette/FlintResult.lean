module

public import Plaquette.FlintArray
public import Plaquette.CanonicalReport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! The canonical phase theorem specialized to an unfrustrated bipartite graph. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Flint
open Square Result Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {g U : ℝ}

theorem bipartite : Bipartite := example_of fixed_electrons

end Flint
end Plaquette
