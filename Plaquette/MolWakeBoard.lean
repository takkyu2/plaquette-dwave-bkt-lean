module

public import Plaquette.WakeResult
public import Plaquette.MolSillHot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Work at an arbitrary background twist in the molecular system. -/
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

def board (c : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)) (w a : LinkField n) :=
  (doubled n r m).op (H c n) + ∑ e, changeEdge c w a e

theorem board_symm (c : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)) (w a : LinkField n) :
    (board c w a).IsSymm := (show ((doubled n r m).op (H c n)).IsSymm by rw [IsSymm,← Amplify.adj,(H_symm _ _).eq]).add (change_symm ..)

theorem physical_board (c : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)) (β : ℝ)
    (w a : LinkField n) :
    realGen (localGen c none β n) (edgeGen c none β) w a = (-β) • board c w a := by
  rw [realGen,gen_split,dbl_add,symmPart_add_symm (dbl_symm (physical_symm ..)),physical_gen,
    dbl_real,real_delta,← smul_add,board,doubled_op]

theorem compressed (c : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)) (u : ℕ) (β : ℝ)
    (w a : LinkField n) :
    realGen (localGen c (some u) β n) (edgeGen c (some u) β) w a =
      cut u ((-β) • board c w a) := by
  have hh (K X : Sq (Indices n r m)) : cut u (K+X) = cut u K + cut u X := rfl
  rw [realGen,gen_split,dbl_add,symmPart_add_symm (dbl_symm (physical_symm ..)),physical_gen,
    board,smul_add,hh,doubled_op,cut_basic,cut_change]

theorem board_eq (c : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m))
    (w a θ : LinkField n) :
    board c w a = board c 1 θ + ∑ e, (changeEdge c w a e - changeEdge c 1 θ e) := by
  rw [board,board,sum_sub_distrib]
  abel


end Still
end Mol
end Plaquette
