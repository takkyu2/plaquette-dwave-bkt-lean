module

public import Plaquette.MolRigInner
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Separate all additive constants, retaining the entire chemical term. -/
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

def homeTotal (n r m : ℕ) :=
  ∑ v : Point n r, (homeBase P m v + homeHop P m v)

theorem onsite_real (n r m : ℕ) (C : ℝ) :
    (∑ x : Site n, onsite (hub P r m C) x) =
      homeTotal P n r m + ∑ e : Bond n, hidden (r:=r) P m C e := by
  rw [homeTotal,Fintype.sum_prod_type (α₁:=Site n) (α₂:=Bead r),Fintype.sum_prod_type (α₁:=Site n) (α₂:=Bool),
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [atoms_real,links_real,← add_assoc,sum_add_distrib]

theorem local_cell (v : Point n r) (m : ℕ) :
    embedCell (installAll n r m) v (P.trueCell (Plaquette.Track.Label m)) =
      (-P.β) • ((homeBase P m v + homeHop P m v) +
        localEnergy P (Plaquette.Track.Label m) • (1:Sq (Space n r m))) := by
  rw [Tuning.trueCell,Intra.exact,map_smul,embed_actual,true_electron P _ ((seated _).back v)]
  rfl

def energyShift (n r m : ℕ) :=
  (∑ _ : Point n r, (-P.β) * localEnergy P (Plaquette.Track.Label m)) +
  ∑ _ : Leg n r, edgeShift P (allShifts m)

theorem base_real (n r m : ℕ) :
    baseOp P (installAll n r m) (allShifts m) (univ:Finset (Point n r)) (univ:Finset (Leg n r)) =
      (-P.β) • homeTotal P n r m + energyShift P n r m • (1:Sq (Space n r m)) := by
  simp only [baseOp,local_cell,energyShift,homeTotal,smul_add,sum_add_distrib,
    sum_smul,add_smul,smul_sum,smul_smul,add_assoc]

end Track
end Mol
end Plaquette
