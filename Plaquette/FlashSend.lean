module

public import Plaquette.FlashGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Transport of the short-interval insertions and traces across a bond cut. -/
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


namespace Flash
open Optic.Blink
variable (S : Solid n) (σ : Option Bool)

variable (a : Fin n) (b : Cycle d)

theorem send (s : Bool) (i : Slot (Half a d)) (u z : Bool) :
    sourceAt S σ stage (spin (cells a b) s i) u z =
      multiplier s i.2.1 (tint a i.1) •
        (foldMap a b).push (onSide (Mirror.parity (Strip a d)) s (sourceAt S σ (desk a) i) u z) := by
  change _ = _ • (foldMap a b).push (halfPush s (sourceAt S σ (desk a) i u z))
  cases z
  · cases s <;> simp [sourceAt,active,halfPush]
  simp only [sourceAt,active,ite_true,tone,spin,← docking_desk a b,docking,foldMap,Fintype.sum_bool,
    send_signal (plan a b) (colors a d) _ (common a i.1 false),
    send_signal (plan a b) (colors a d) _ (common a i.1 true),
    half_add,half_scale,map_add,map_smul,smul_add,smul_comm (multiplier s i.2.1 _)]

variable (hd : 0 < d) (he : Even d) (hg : 0 < g) (hp : 0 < δ) (ht : δ ≤ β)
include he hg hp ht

theorem place (u : Bool) :
    runs ((S.transfer hd).total g) β δ u = (foldMap a b).push ((wall S a b g β δ).rate u) := by
  apply board_push S g a b (Blink.span β δ) hd he hg.le
  intro z; cases z
  · exact sub_nonneg.mpr ht
  exact hp.le

theorem trace_four (i j : Slot (Half a d)) (s t : Bool) :
    quartet (runs ((S.transfer hd).total g) β δ) ticks
      (sourceAt S σ stage (spin (cells a b) s i)) (sourceAt S σ stage (spin (cells a b) t j)) =
    quartet (wall S a b g β δ).rate ticks
      (onSide (Mirror.parity (Strip a d)) s (sourceAt S σ (desk a) i))
      (onSide (Mirror.parity (Strip a d)) t (sourceAt S σ (desk a) j)) := by
  exact (route_four _ (foldMap a b).traceR (place S a b hd he hg hp ht) ticks
    (fun _ => multiplier s i.2.1 (tint a i.1)) (fun _ => multiplier t j.2.1 (tint a j.1))
    (send S σ a b s i) (send S σ a b t j)).trans
    (by rw [multiplier_sq (tint_sq a i.1),multiplier_sq (tint_sq a j.1),one_mul,one_mul])

theorem form (w : Grid n d → ℝ) :
    measured S σ ((S.transfer hd).total g) β δ w =
    (wall S a b g β δ).responseForm ticks (sourceAt S σ (desk a))
      (coeff S σ (w ∘ cells a b false)) (coeff S σ (w ∘ cells a b true))
      (Mirror.parity (Strip a d)) := by
  rw [measured,split_charge (divide_slot (divide_cells a b))
    (coeff S σ (w ∘ cells a b false)) (coeff S σ (w ∘ cells a b true)) _
    (coeff_spin S σ (cells a b) w)]
  unfold Surface.Slice.responseForm
  refine congrArg (fun K => quadSum K (coeff S σ (w ∘ cells a b false))
    (coeff S σ (w ∘ cells a b true))) ?_
  funext i j s t
  exact trace_four S σ a b hd he hg hp ht i j s t

theorem blank :
    Surface.Slice.blank (wall S a b g β δ).rate ticks =
      Time.partition ((S.transfer hd).total g) β := by
  rw [← route_blank _ (foldMap a b).traceR (place S a b hd he hg hp ht),no_tags]

end Flash
end Fold


end Dimer
end Mol
end Plaquette
