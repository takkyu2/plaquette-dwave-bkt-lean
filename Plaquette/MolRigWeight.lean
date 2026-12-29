module

public import Plaquette.MolRigField
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! All physical weights have one common positive multiplier. -/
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

open NormedSpace
theorem full_link (B : Op (Modes n r m)) (z : LinkField n) :
    (exp (fullGen P r m C z) * tint _ B).trace =
      linkTrace (localGen (hub P r m C) none P.β n) (edgeGen (hub P r m C) none P.β)
        (block none B) 1 z := by
  exact view_link ((-P.β) • ∑ x : Site n, onsite (hub P r m C) x)
    (fun e => (-P.β) • transfer (hub P r m C) e) B z

variable (hm : Fixed P r m C)
include hm

theorem exact_trace_eq (B : Op (Modes n r m)) (z : LinkField n) :
    exactTrace hr P (allShifts m) (installAll n r m) B z =
      (Real.exp (energyShift P n r m):ℂ) *
        linkTrace (localGen (hub P r m C) none P.β n) (edgeGen (hub P r m C) none P.β)
          (block none B) 1 z := by
  rw [exactTrace,field_real hr P hm,Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    Plaquette.Cellar.Wire.scalar_exp,Matrix.mul_smul,mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul,
    full_link,Complex.ofReal_exp]

theorem physically {B : Op (Modes n r m)} (hb : neutral (installAll n r m) B) (j : Current n) :
    exactWeight hr P (allShifts m) (installAll n r m) B j = Real.exp (energyShift P n r m) *
      Harmonic.coeff (hub P r m C) none P.β (block none B) j := by
  have h : Laurent (exactTrace hr P (allShifts m) (installAll n r m) B)
      (fun j => ↑(Real.exp (energyShift P n r m) *
        Harmonic.coeff (hub P r m C) none P.β (block none B) j)) := by
    intro z
    rw [exact_trace_eq hr P hm]
    refine ((Harmonic.electronic (hub P r m C) none P.β (by intro _ ht;contradiction)
      (block none B) z).mul_left _).congr_fun ?_
    intro i
    simp only [Complex.ofReal_mul];ring
  exact Complex.ofReal_inj.mp
    (congrFun ((exact_laurent hr P (allShifts m) (installAll n r m) hb).unique h) j)

end Track
end Mol
end Plaquette
