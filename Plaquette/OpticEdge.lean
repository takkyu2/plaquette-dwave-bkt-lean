module

public import Plaquette.OpticBlend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Replace each infinitesimally localized pair by its nearest two distinct bin edges. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time
variable {m : ℕ} {δ : ℝ}
def before (δ : ℝ) (i : Fin m) := δ*(i.val:ℝ)
def after (δ : ℝ) (j : Fin m) := δ*((m:ℝ)-j.val)
def edgePair {κ : Type} [Fintype κ] [DecidableEq κ] (H : Sq κ)
    (A : Bool → Sq κ) (δ : ℝ) (i j : Fin m) :=
  stripe H (before δ i) (sep δ i j) (after δ j) A A

theorem span_time (δ : ℝ) (i j : Fin m) :
    before δ i + sep δ i j + after δ j = length m δ := by
  rw [before,sep,after,length];ring
theorem before_nn (hp : 0 ≤ δ) (i : Fin m) : 0 ≤ before δ i := by
  unfold before;positivity
theorem after_nn (hp : 0 ≤ δ) (i : Fin m) : 0 ≤ after δ i :=
  mul_nonneg hp (sub_nonneg.mpr (by exact_mod_cast i.isLt.le))
theorem sep_nn (hp : 0 ≤ δ) {i j : Fin m} (h : i < j) : 0 ≤ sep δ i j :=
  mul_nonneg hp (sub_nonneg.mpr (by exact_mod_cast (Fin.lt_def.mp h).le))
theorem length_eq (m : ℕ) (δ : ℝ) : length m δ = 80 * unit m δ := by
  rw [unit]; ring

end Optic
end Mol
end Plaquette
