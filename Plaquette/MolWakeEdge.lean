module

public import Plaquette.MolWakeBoard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Uniform cost for perturbations from any purely imaginary origin. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Net Filter Topology
open Plaquette.Wake
open Mol.Track Mol.Seam Mol.Cellar.Wire
open Mol.Alcove (Band Indices Enough regularity slice_cut bounded real_sector mild toll enough_boxes)
open Plaquette.Alcove (mean State slice weights slice_proj cut cut_pos cut_basic cut_change at_end)
open Square (changeEdge change_symm real_delta total_loss scaled_loss)
namespace Still
set_option synthInstance.maxSize 4096
variable {n r m u : ℕ} {P : Tuning} {c β : ℝ}
    {θ w a : LinkField n} {x : Site n} {s : Finset (Bond n)}
    {G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)}

theorem difference (hv : Cheap P r m c) (h : Disc x s w a) (hp : Pure θ) (e : Bond n) :
    Incident e (changeEdge (hub P r m c) w (θ+a) e - changeEdge (hub P r m c) 1 θ e)
      (loss x s e / 32768 * (P.g*(enlarged m/2))) := by
  have hh := h.neg.step hp.neg e
  rw [← neg_add,Pi.neg_apply,Pi.neg_apply] at hh
  rw [changeEdge,changeEdge,ways,Pi.one_apply,one_mul,one_mul]
  exact hv.modified e (h.step hp e) hh

theorem entire (hv : Cheap P r m c) (h : Disc x s w a) (hp : Pure θ) (e : Bond n) :
    Incident e (changeEdge (hub P r m c) w (θ+a) e) (1 * (P.g*(enlarged m/2))) := by
  have hh := h.neg.size hp.neg e
  rw [← neg_add,Pi.neg_apply] at hh
  rw [changeEdge,show (1:ℝ)*(P.g*(enlarged m/2)) = (32768/32768)*(P.g*(enlarged m/2)) by norm_num]
  exact hv.modified e ((h.size hp e).trans (by norm_num)) (hh.trans (by norm_num))

end Still
end Mol
end Plaquette
