module

public import Plaquette.MolRigSpace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! An odd-orbital hop as the four signed physical hops of a channel. -/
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

open Plaquette.Lattice (modeOp)
def legMode (u : Point n r) (i : Copy m) (k b l : Bool) : Modes n r m :=
  (u.1,(u.2,i,endpt k l),b)

def joinPort (u v : Point n r) (i j : Copy m) (t : ℝ) (k : Molecule.FLink) :=
  move u.1 v.1 (viaF t u.2 v.2 (i,j,k))

theorem crossPlate (h : (u,i₀) ≠ (v,j₀)) : Mol.Apart (sitePlate u i₀) (sitePlate v j₀) :=
  seated (installAll n r m) (i:=(u,i₀)) (j:=(v,j₀)) h

theorem leg_field (u : Point n r) (i : Copy m) (k b t : Bool) :
    (sitePlate u i).atSite (Mol.field (sitePlate u i) (k,b) t) =
      modeOp t (legMode u i k b false) - modeOp t (legMode u i k b true) := by
  have s : (sitePlate u i).side = i.1 := rfl
  rw [Mol.field,s,arm_eq,map_sub,physical_plate,install_act,install_act]
  simp only [place_eq,mapped_pin,legMode]

theorem physical_shaft (h : (u,i₀) ≠ (v,j₀)) (k b : Bool) (t : ℝ) :
    ∑ i, ∑ j, (-(t*Molecule.pm i*Molecule.pm j/2)) •
      hop order (legMode v j₀ k b j) (legMode u i₀ k b i) =
      t • shaft (sitePlate u i₀) (sitePlate v j₀) (k,b) true false := by
  rw [shaft_rev (crossPlate h).symm,shaft,leg_field,leg_field]
  simp only [Fintype.sum_bool,hop,modeOp,ite_true,Bool.false_eq_true,ite_false,Molecule.pm,
    sub_mul,mul_sub]
  module

theorem physical_move (h : (u,i₀) ≠ (v,j₀)) (t : ℝ) :
    (∑ k, joinPort u v i₀ j₀ t k) = t • forward (sitePlate u i₀) (sitePlate v j₀) := by
  simp only [joinPort,Molecule.FLink,Fintype.sum_prod_type,move,viaF,forward,Channel,smul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [← physical_shaft h]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  rfl

theorem physical_both (h : (u,i₀) ≠ (v,j₀)) (t : ℝ) :
    (∑ k, both (joinPort u v i₀ j₀ t k)) = t • Duo.hop2 (sitePlate u i₀) (sitePlate v j₀) := by
  simp only [both,sum_add_distrib,← transpose_sum,physical_move h,transpose_smul,
    oriented (crossPlate h),smul_add]

end Track
end Mol
end Plaquette
