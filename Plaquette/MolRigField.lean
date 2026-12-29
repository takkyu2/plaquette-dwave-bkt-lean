module

public import Plaquette.MolRigShift
public import Plaquette.RigTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The current-generating matrix of the subdivided seven-site molecular array for arbitrary complex edge angles. -/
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

def fullGen (r m : ℕ) (C : ℝ) (z : LinkField n) :=
  gen ((-P.β) • ∑ x : Site n, onsite (hub P r m C) x)
    (fun e => (-P.β) • transfer (hub P r m C) e) 1 z

variable (hm : Fixed P r m C)
include hm

theorem hide_port (e : Bond n) (z : LinkField n) :
    (∑ i : Fin (r+1), stepDir (currentOp P (layout n hr) (allShifts m) (installAll n r m) (e,i))
      (signal r z (e,i))) =
      tint _ ((-P.β) • hidden (r:=r) P m C e) +
        stepDir ((-P.β) • transfer (hub P r m C) e) (z e) := by
  rw [Fin.sum_univ_castSucc,port_actual hr P hm,last_hop]
  rw [show signal r z (e,Fin.last r) = z e by simp [signal]]
  refine congrArg (· + _) ?_
  rw [hidden,smul_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [port_actual hr P hm,signal,Fin.castSucc_ne_last,ite_false,stepDir,neg_zero,Complex.exp_zero,
    one_smul,both,smul_add,transpose_smul,map_add]

theorem field_real (z : LinkField n) :
    Mol.Cellar.Wire.field P (layout n hr) (allShifts m) (installAll n r m) 1 (signal r z) univ univ =
      fullGen P r m C z + (energyShift P n r m:ℂ) • (1:CM (Space n r m)) := by
  rw [field_coeff,lineSum,base_real,Fintype.sum_prod_type (α₁:=Bond n) (α₂:=Fin (r+1))]
  simp only [hide_port hr P hm,sum_add_distrib,← map_sum,← Finset.smul_sum]
  have he : fullGen P r m C z =
      tint _ ((-P.β) • ∑ x : Site n, onsite (hub P r m C) x) +
        ∑ e, stepDir ((-P.β) • transfer (hub P r m C) e) (z e) := by
    simp only [fullGen,gen,Pi.one_apply,one_mul];rfl
  rw [he,onsite_real P,smul_add,map_add,map_add,map_smul,map_smul,map_one,
    Complex.coe_smul]
  abel

end Track
end Mol
end Plaquette
