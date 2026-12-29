module

public import Plaquette.CutPaper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Pulling the full four-label insertion through the signed Fock equivalence. -/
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


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}

variable (S : Solid n) (a : Fin n) (b : Cycle d)
    (hd : 0 < d) (he : Even d) (hg : 0 < g)
    (hm : Optic.Mesh m δ) (ht : 80*N ≤ β/Optic.unit m δ)
include he hg hm ht


theorem generator (u : Tick N m) :
    run ((S.transfer hd).total g) β δ u = (foldMap a b).push ((panel S a b g β δ N m).rate u) :=
  board_push S g a b _ hd he hg.le (duration_nn hm ht) u

theorem quarter (i j : Label (Half a d) N m) (s t : Bool) :
    quartet (run ((S.transfer hd).total g) β δ) (circle N m)
      (ink S.l δ stage (twirl (cells a b) s i)) (ink S.l δ stage (twirl (cells a b) t j)) =
    quartet (panel S a b g β δ N m).rate (circle N m)
      (onSide (Mirror.parity (Strip a d)) s (ink S.l δ (desk a) i))
      (onSide (Mirror.parity (Strip a d)) t (ink S.l δ (desk a) j)) := by
  exact (route_four _ (foldMap a b).traceR (generator S a b hd he hg hm ht) (circle N m)
    (fun _ => multiplier s i.2.2.1 (tint a i.1)) (fun _ => multiplier t j.2.2.1 (tint a j.1))
    (send_ink a b _ _ s i) (send_ink a b _ _ t j)).trans
    (by rw [multiplier_sq (tint_sq a i.1),multiplier_sq (tint_sq a j.1),one_mul,one_mul])

theorem quarter_eq (w : Grid n d → ℝ) :
    measure S.l ((S.transfer hd).total g) β δ N m w =
    (panel S a b g β δ N m).responseForm (circle N m) (ink S.l δ (desk a))
      (pencil S.l δ (w ∘ cells a b false)) (pencil S.l δ (w ∘ cells a b true))
      (Mirror.parity (Strip a d)) := by
  rw [measure,split_charge (divide_label (divide_cells a b))
    (pencil S.l δ (w ∘ cells a b false)) (pencil S.l δ (w ∘ cells a b true)) _
    (pencil_twirl S.l δ (cells a b) w)]
  unfold Surface.Slice.responseForm
  refine congrArg (fun K => quadSum K (pencil S.l δ (w ∘ cells a b false))
    (pencil S.l δ (w ∘ cells a b true))) ?_
  funext i j s t
  exact quarter S a b hd he hg hm ht i j s t

theorem plain :
    Surface.Slice.blank (panel S a b g β δ N m).rate (circle N m) =
      Time.partition ((S.transfer hd).total g) β := by
  rw [← route_blank _ (foldMap a b).traceR (generator S a b hd he hg hm ht),Bins.blank _ _ _ hm]

end Fold


end Dimer
end Mol
end Plaquette
