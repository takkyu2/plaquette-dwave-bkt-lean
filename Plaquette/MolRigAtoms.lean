module

public import Plaquette.MolGridH
public import Plaquette.MolRigTax
public import Plaquette.MolRigPort
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Push the full seven-site operator into the physical periodic electron Hilbert space. -/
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

theorem number_actual (v : Point n r) (i : Copy m) (j : Fin 7) (b : Bool) :
    (sitePlate v i).atSite (number (Seven.slot j b)) =
      number (v.1,(v.2,i,face i.1 j),b) := by
  rw [physical_plate,← occupancy Fin.val,map_mul,Rep.tr,installed,slot_eq,occupancy]

def localV (s : Bool) (a : Atom) :=
  -P.U/2 + Molecule.pm s * Molecule.offset P.l.μ P.l.α a - chemical P*P.g^2

theorem site_actual (v : Point n r) (i : Copy m) :
    (sitePlate v i).atSite (∑ j, atomCost i.1 P.U P.l.μ P.l.α (chemical P*P.g^2) j) =
      ∑ a, siteTerm P.U (localV P i.1 a) v.1 (v.2,i,a) := by
  rw [map_sum,← Equiv.sum_comp (face i.1) (fun a => siteTerm P.U (localV P i.1 a) v.1 (v.2,i,a))]
  simp only [atomCost,rep,occ,map_add,map_smul,map_mul,number_actual,localV,siteTerm]

def molecularLink (v : Point n r) (i : Copy m) (c : Link Atom) :=
  both (move v.1 v.1 ((v.2,i,c.1),(v.2,i,c.2.1),c.2.2))

theorem line_actual (v : Point n r) (i : Copy m) (c : Link Atom) :
    (sitePlate v i).atSite (readLink line i.1 c) = molecularLink v i c := by
  rw [physical_plate,readLink,line,Seven.link_eq]
  simp only [molecularLink,both,move,map_smul,map_neg,map_add,Rep.tr,map_sum,hop,map_mul,installed,
    slot_eq,Equiv.apply_symm_apply,transpose_neg,transpose_smul,neg_smul,smul_neg,smul_add,neg_add]

theorem molecule_actual (v : Point n r) (i : Copy m) :
    (sitePlate v i).atSite (moleculeH P) =
      (∑ a, siteTerm P.U (localV P i.1 a) v.1 (v.2,i,a)) +
      ∑ k, molecularLink v i (Molecule.core P.d P.l.t i.1 k) := by
  rw [moleculeH,neg_mul,neg_smul,← sub_eq_add_neg,grid_h i.1,map_add,site_actual,map_sum]
  simp only [line_actual]

end Track
end Mol
end Plaquette
