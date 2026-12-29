module

public import Plaquette.MolRigMotion
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Microscopic hopping for the full set of pairs, including both last links. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

def onWire (m : ℕ) (t : ℝ) (u v : Point n r) :=
  ∑ e : Molecule.Channel m, move u.1 v.1 (viaF t u.2 v.2 e)

def stream (m : ℕ) (u v : Point n r) :=
  ∑ o, ∑ i, forward (sitePlate u i) (sitePlate v ((allShifts m).image o i))

theorem wire_real (h : u ≠ v) (t : ℝ) : onWire m t u v = t • stream m u v := by
  rw [onWire,Fintype.sum_prod_type,stream,
    all_targets (fun i j : Copy m => forward (sitePlate u i) (sitePlate v j)),smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  exact physical_move (u:=u) (v:=v) (i₀:=i) (j₀:=j) (fun he => h (congrArg Prod.fst he)) t

def partHop (m : ℕ) (C : ℝ) (p : Leg n r) :=
  onWire m (Molecule.between r m P.g C) (start p) (finish p)

theorem last_hop (e : Bond n) :
    partHop P m C (e,Fin.last r) = transfer (hub P r m C) e := by
  rw [partHop,finish_last];rfl

theorem port_actual (hm : Fixed P r m C) (p : Leg n r) :
    currentOp P (layout n hr) (allShifts m) (installAll n r m) p =
      (-P.β) • partHop P m C p := by
  rw [partHop,wire_real (start_diff hr p),show Molecule.between r m P.g C = _ from hm,smul_smul]
  rfl

end Track
end Mol
end Plaquette
