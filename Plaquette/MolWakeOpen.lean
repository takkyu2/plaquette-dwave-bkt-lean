module

public import Plaquette.MolWakeEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Uniformity in the two independently twisted directions in the molecular grand ensemble. -/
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

theorem grand (hv : Cheap P r m c) (hβ : 0 ≤ β)
    (hb : meter r m β (P.g*reachCost r m) ≤ 1/4) (n : ℕ) :
    Quiet (hub P r m c) n none β := by
  let : Nonempty (RealIndex n r m) := ⟨∅,Or.inl rfl⟩
  intro θ w a x s hp h
  rw [physical_board,physical_board]
  let G := hub P r m c
  let Y := board G w (θ+a)
  let X := board G 1 θ
  let B := fun e => changeEdge G w (θ+a) e - changeEdge G 1 θ e
  have hy : Y.IsSymm := board_symm ..
  have hx : X.IsSymm := board_symm ..
  have hw : Exposed P m r Y := by
    have he := hv.expose (V:=fun e =>
      (doubled n r m).op (both (transfer G e)) + changeEdge G w (θ+a) e)
      (fun e => hv.combined (entire hv h hp e) le_rfl)
    rw [sum_add_distrib,← add_assoc,Flux.home,← doubled_op] at he
    unfold Y board
    rw [H,map_add,map_sum,map_sum]
    rw [map_sum] at he
    exact he
  refine Gibbs.endpoint (hy.smul _) (hx.smul _) ?_
  have he : (-β) • Y - (-β) • X = (-β) • ∑ e, B e := by
    rw [show Y = X + ∑ e, B e from board_eq G w (θ+a) θ,smul_add,add_sub_cancel_left]
  rw [he,map_smul,map_sum,smul_eq_mul,Finset.mul_sum]
  refine le_trans (b:=∑ e, loss x s e / 32768 * (1/4)) (sum_le_sum fun e _ => ?_) ?_
  · have hs := (scaled_loss x s e).1
    exact (hw.touch hv.matchL hv.pos hy hβ (difference hv h hp e) hs).trans
      (mul_le_mul_of_nonneg_left hb hs)
  rw [← Finset.sum_mul]
  linarith [total_loss x s]

end Still
end Mol
end Plaquette
