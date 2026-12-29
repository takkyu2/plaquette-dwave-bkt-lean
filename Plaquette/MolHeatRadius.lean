module

public import Plaquette.MolHeatSupport
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Handle both hopping directions in the complex polydisk used for the hot expansion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire
open Molecule (viaF M)
variable {P : Tuning} {c : ℝ} {x y : Site n}


def enlarged (m : ℕ) := 1048576*out m
def reachCost (r m : ℕ) := inner r m + 4 * enlarged m

theorem enlarged_nn (m : ℕ) : 0 ≤ enlarged m := by unfold enlarged out; positivity
theorem reach_nn (r m : ℕ) : 0 ≤ reachCost r m := by
  unfold reachCost inner enlarged out
  positivity
theorem enlarged_le (r m : ℕ) : enlarged m ≤ reachCost r m := by
  have : 0 ≤ inner r m := by unfold inner; positivity
  unfold reachCost
  linarith [enlarged_nn m]

namespace Cheap
variable (h : Cheap P r m c)
include h

theorem budget_bound : 8*budget (hub P r m c) ≤ P.g * out m := by
  rw [hub,Molecule.budget_eq,out]
  linarith [mul_le_mul_of_nonneg_left h.across (sq_nonneg (M m))]

theorem original (e : Bond n) :
    Incident e ((doubled n r m).op (both (transfer (hub P r m c) e))) (P.g*out m) := by
  have ht := transmit h.enough P m c e 1
  dsimp only at ht
  rw [one_smul,norm_one,← doubled_op] at ht
  rw [both,map_add,Amplify.adj]
  exact (ht.add ht.tr).mono (by linarith [h.budget_bound])

theorem modified (e : Bond n) {z w : ℂ} {u : ℝ} (hz : ‖z‖ ≤ u) (hw : ‖w‖ ≤ u) :
    Incident e (Square.twoWay (block none (transfer (hub P r m c) e)) z w)
      (u/32768 * (P.g*(enlarged m/2))) := by
  rw [Square.twoWay,dbl_transpose]
  refine ((transmit h.enough P m c e z).add
    (transmit h.enough P m c e (star w)).tr).evenPart.mono ?_
  rw [norm_star,enlarged]
  have hm := budget_nonneg (hub P r m c)
  have hp := h.pos
  linarith only [mul_le_mul_of_nonneg_right hz hm,mul_le_mul_of_nonneg_right hw hm,
    mul_le_mul_of_nonneg_left h.budget_bound ((norm_nonneg _).trans hz),
    mul_nonneg ((norm_nonneg _).trans hz) (mul_nonneg hp (out_nn m))]

theorem combined {e : Bond n} {Y : Sq (Labels n r m)} {t : ℝ}
    (hy : Incident e Y (t * (P.g*(enlarged m/2)))) (ht : t ≤ 1) :
    Incident e ((doubled n r m).op (both (transfer (hub P r m c) e)) + Y)
      (P.g * enlarged m) := by
  refine ((h.original e).add hy).mono ?_
  have hh := mul_le_mul_of_nonneg_right ht
    (mul_nonneg h.pos (div_nonneg (enlarged_nn m) (by norm_num : (0:ℝ) ≤ 2)))
  unfold enlarged at *
  linarith [mul_nonneg h.pos (out_nn m)]

end Cheap

end Seam
end Mol
end Plaquette
