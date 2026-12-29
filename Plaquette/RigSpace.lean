module

public import Plaquette.TrackRigid
public import Plaquette.TrackRead
public import Plaquette.Atomic
public import Plaquette.RealD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The mode order and pair operators of the original four-site Hubbard cell. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

def physical (n r m : ℕ) : Rig (Point n r) (Label m) (Modes n r m) where
  toFun p := place p.1.1 (p.1.2,p.2.1) p.2.2
  invFun p := ((p.1,p.2.1.1),p.2.1.2.1,enumerate (p.2.1.2.2,p.2.2))
  left_inv p := by simp [Square.place,cornerMode]
  right_inv p := by simp [Square.place,cornerMode]

def installAll (n r m : ℕ) : Seating (Point n r) (Label m) (Modes n r m) :=
  (physical n r m).toEmbedding

def sitePlate (u : Point n r) (i : Copy m) := plate (installAll n r m) u i

theorem physical_plate (u : Point n r) (i : Copy m) :
    sitePlate u i = install (place u.1 (u.2,i)) false := rfl

theorem lift_actual (u : Point n r) (i : Copy m) (A : Op Local.Orb) :
    (sitePlate u i).atSite A = Wedge.embed (place u.1 (u.2,i)) A := rfl

theorem physical_pair (u : Point n r) (i : Copy m) :
    (sitePlate u i).atSite Local.pairD = pair (fun j => (u.2,i,j) : Fin 4 → Orb r m) u.1 := by
  have h := install_pair (place u.1 (u.2,i)) false
  simp only [place_eq] at h
  exact h

variable (F : Point n r → ℕ → Copy m)
theorem physical_pair_pair (x y : Site n) :
    dPair (installAll n r m) F (joint r x) (joint r y) =
      observable (corner r (F (joint r x) 0)) (corner r (F (joint r y) 0)) x y := by
  rw [dPair,Rep.tr]
  exact congrArg₂ (· * ·) (physical_pair (joint r x) _)
    (congrArg Matrix.transpose (physical_pair (joint r y) _))

def chemical := Local.potential P.l P.U P.d P.g P.γ
def hub (r m q : ℕ) := model r m q P.U P.d P.g P.lam (chemical P)

theorem weak_unit (m : ℕ) (g : ℝ) : weak m g = g * Intra.unitJ (Label m) := by
  simp [weak,Intra.unitJ,pop,Label,ZMod.card]

end Track
end Plaquette
