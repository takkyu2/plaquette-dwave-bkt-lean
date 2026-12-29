module

public import Plaquette.MolWireHop
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Six exact two-end events. The longitudinal scalar shift is included in the identity event. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo

def send : Fin 6 → Note :=
  ![.unit,.axis,.axis,.unit,.climb false,.climb true]
def receive : Fin 6 → Note :=
  ![.unit,.axis,.unit,.axis,.climb true,.climb false]

def coeff (j q f γ : ℝ) (z : ℂ) : Fin 6 → ℂ :=
  ![-((q:ℂ)*γ^2+2*f*γ),q,f,f,-((j:ℂ)/2)*Complex.exp (2*z),-((j:ℂ)/2)*Complex.exp (-(2*z))]

def chargePrice (l : Levels) (o : Bool) (γ : ℝ) (z : ℂ) :=
  coeff (Jw l o) (Zw l o) 0 γ z

theorem total_sample (j q f γ r : ℝ) (z : ℂ) :
    ∑ c, coeff j q f γ z c * (send c).sample r γ * (receive c).sample r γ =
      -((j*r^2:ℝ):ℂ) * Complex.cosh (2*z) := by
  simp [Fin.sum_univ_succ,coeff,send,receive,Note.sample,Complex.cosh]
  ring

def active (D F : Rep κ) (l : Levels) (c : Fin 6) :=
  piece D F l (send c).ink (receive c).ink

theorem tilted_id (F : Rep κ) (l : Levels) (z : ℂ) :
    tilt F z ((place F l).op 1) = tint κ ((place F l).op 1) := by
  rw [placed_one,tilt_low]

theorem tilted_axis (F : Rep κ) (l : Levels) (z : ℂ) :
    tilt F z ((place F l).op axial) = tint κ ((place F l).op axial) :=
  tilt_diag _ _ _ _

theorem unit_piece (D F : Rep κ) (l : Levels) :
    piece D F l 1 1 = bed2 D F l := by rw [piece,placed_one,placed_one,bed2]

theorem six (h : Apart D F) (l : Levels) (U d γ : ℝ) (z : ℂ) :
    tilt F z (link D F l U d) - (outside l (between D F) γ) • tint κ (bed2 D F l) =
      ∑ c, chargePrice l (between D F) γ z c • tint κ (active D F l c) := by
  rw [link_eq,← unit_piece]
  simp only [piece,map_add,map_sub,map_smul,map_mul,tilt_place h,tilted_id,tilted_axis,tilt_up,
    tilt_down,Matrix.mul_smul]
  simp [Fin.sum_univ_succ,chargePrice,coeff,active,send,receive,Note.ink,ladder,piece,
    ← Complex.coe_smul,outside]
  module

end Wire

end Cellar
end Mol
end Plaquette
