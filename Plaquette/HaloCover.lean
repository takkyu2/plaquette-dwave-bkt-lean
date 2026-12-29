module

public import Plaquette.LumenPath
public import Plaquette.HaloResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Supply the microscopic comparison data for every choice of field in the interval. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q d c : ℕ} {P : Tuning} {B : Provision c r m q}

open Matrix Tensor Plaquette.Lattice Crown Filter Topology Coarse.Choices Seed.Coat Veil
open Elbow
set_option synthInstance.maxSize 4096
variable {a b σ : ℝ} {l : Form} {f g : ℕ → Copy m} (h : Window P B σ)

namespace Tide
open Angular Cellar.Wire.Vapor
variable {s ρ : ℝ} {θ : ℕ → ℝ} {j : ℕ → ℕ}

include h in
theorem sweep :
    Result.Spans (fun s => hub (vary P σ s) r m q) (corner r) P.β fieldBand :=
  fun _ hθ => ⟨_,_,path_covered h (Eventually.of_forall hθ)⟩

end Tide
end Track
end Plaquette
