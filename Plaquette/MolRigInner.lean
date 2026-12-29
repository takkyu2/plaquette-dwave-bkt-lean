module

public import Plaquette.MolRigAtoms
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Combine the active molecules, internal complete graph and open subdivision segments. -/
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

def homeHop (m : ℕ) (v : Point n r) := P.g • Intra.T (sitePlate (m:=m) v)
def homeBase (m : ℕ) (v : Point n r) :=
  ∑ i : Copy m, (sitePlate v i).atSite (moleculeH P)

def hidden (m : ℕ) (C : ℝ) (e : Bond n) :=
  ∑ i : Fin r, both (partHop P m C (e,i.castSucc))

def internalLink (v : Point n r) (c : Molecule.Channel m) :=
  both (move v.1 v.1 (viaF
    (if order c.1 < order c.2.1 then P.g / Real.sqrt (M m) else 0) v.2 v.2 c))

theorem home_real (m : ℕ) (v : Point n r) :
    ∑ c : Molecule.Channel m, internalLink P v c = homeHop P m v := by
  rw [homeHop,Intra.T,smul_smul,← weak_unit,smul_sum,Fintype.sum_prod_type]
  change _ = ∑ e : Edge (Label m), (P.g / Real.sqrt (M m)) •
    Duo.hop2 (sitePlate v (Intra.left e)) (sitePlate v (Intra.right e))
  rw [Intra.oriented_sum (fun i j : Copy m =>
    (P.g / Real.sqrt (M m)) • Duo.hop2 (sitePlate v i) (sitePlate v j))]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : order i < order j
  · simp only [internalLink,ite_eq_left h]
    exact physical_both (u:=v) (v:=v) (i₀:=i) (j₀:=j)
      (fun e => h.ne (congrArg order (congrArg Prod.snd e))) _
  simp [internalLink,h,viaF,both,move]

def linksInside (r m : ℕ) (C : ℝ) (x : Site n) :=
  ∑ p : (Bead r × Molecule.Channel m) ⊕ (Bool × Fin r × Molecule.Channel m),
    both (move x x (Molecule.inside P.d P.l.t P.g C (.inr p)))

theorem hidden_real (e : Bond n) (k : Fin r) :
    (∑ c, both (move e.1 e.1 (Molecule.inside P.d P.l.t P.g C
      (.inr (.inr (e.2,k,c)) : Molecule.Inside r m)))) = both (partHop P m C (e,k.castSucc)) := by
  rw [partHop,finish_next]
  simp only [onWire,both,transpose_sum,sum_add_distrib]
  rfl

theorem links_real (x : Site n) :
    linksInside P r m C x =
      (∑ b : Bead r, homeHop P m (x,b)) + ∑ a : Bool, hidden (r:=r) P m C (x,a) := by
  rw [linksInside,Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun b _ => home_real P m (x,b)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,hidden]
  exact sum_congr rfl fun k _ => hidden_real P (x,a) k

theorem atoms_real (x : Site n) :
    onsite (hub P r m C) x =
      (∑ b : Bead r, homeBase P m (x,b)) + linksInside P r m C x := by
  rw [onsite,Fintype.sum_sum_type,← add_assoc]
  refine congrArg (· + linksInside P r m C x) ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁:=Bead r)
    (α₂:=Copy m × LinkKey),← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁:=Copy m)
    (α₂:=LinkKey),← sum_add_distrib]
  exact sum_congr rfl fun i _ => (molecule_actual P (x,b) i).symm

end Track
end Mol
end Plaquette
