module

public import Plaquette.MolAtoms
public import Plaquette.MolTrackRigid
public import Plaquette.MolTrackRead
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! From the local molecular pseudospin modes to the physical corner pair observable in the subdivided seven-site molecular array. -/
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

abbrev Modes (n r m : ℕ) := Mode n (Molecule.Orb r m)
abbrev Space (n r m : ℕ) := Fock (Modes n r m)

def physical (n r m : ℕ) : Rig (Point n r) (Label m) (Modes n r m) where
  toFun p := (p.1.1,(p.1.2,p.2.1,(spinMap p.2.1.1 p.2.2).1),(spinMap p.2.1.1 p.2.2).2)
  invFun p := ((p.1,p.2.1.1),p.2.1.2.1,(spinMap p.2.1.2.1.1).symm (p.2.1.2.2,p.2.2))
  left_inv p := by simp
  right_inv p := by simp

def installAll (n r m : ℕ) : Seating (Point n r) (Label m) (Modes n r m) :=
  (physical n r m).toEmbedding

def sitePlate (u : Point n r) (i : Copy m) := plate (installAll n r m) u i

def place (u : Point n r) (i : Copy m) : Orb ↪ Modes n r m :=
  (blockAt i).trans (seat (installAll n r m) u)

theorem physical_plate (u : Point n r) (i : Copy m) :
    sitePlate u i = install (place u i) i.1 := rfl

theorem place_eq (u : Point n r) (i : Copy m) (k : Orb) :
    place u i k = (u.1,(u.2,i,(spinMap i.1 k).1),(spinMap i.1 k).2) := rfl

theorem slot_eq (u : Point n r) (i : Copy m) (k : Fin 7) (s : Bool) :
    place u i (Seven.slot k s) = (u.1,(u.2,i,face i.1 k),s) := by
  rw [place_eq,spinMap_slot]

theorem physical_pair (u : Point n r) (i : Copy m) :
    (sitePlate u i).atSite pairD = pair (fun j => (u.2,i,.inl j) : Fin 4 → Molecule.Orb r m) u.1 := by
  rw [physical_plate]
  exact oriented_D i.1 (place u i) (fun a s => (u.1,(u.2,i,a),s)) (slot_eq u i)

variable (F : Point n r → ℕ → Copy m)
theorem physical_pair_pair (x y : Site n) :
    dPair (installAll n r m) F (joint r x) (joint r y) =
      observable (corner r (F (joint r x) 0)) (corner r (F (joint r y) 0)) x y := by
  rw [dPair,Rep.tr]
  exact congrArg₂ (· * ·) (physical_pair (joint r x) _)
    (congrArg Matrix.transpose (physical_pair (joint r y) _))

def bias (l : Levels) (γ : ℝ) := (rates l).J * (1 + (rates l).v) * γ / 2
def chemical := bias P.l P.γ
def hub (r m : ℕ) (C : ℝ) :=
  Molecule.model r m P.U P.d P.l.μ P.l.t P.l.α P.g C (chemical P)

theorem pop_eq (m : ℕ) : population (Label m) = M m := by
  simp [population,M,pop,Label,ZMod.card]

theorem weak_unit (m : ℕ) (g : ℝ) : g / Real.sqrt (M m) = g * Intra.unitJ (Label m) := by
  rw [Intra.unitJ,pop_eq,Real.sqrt_inv,div_eq_mul_inv]

def Fixed (r m : ℕ) (C : ℝ) : Prop :=
  Molecule.between r m P.g C = P.g * (P.lam * Intra.unitJ (Label m))

end Track
end Mol
end Plaquette
