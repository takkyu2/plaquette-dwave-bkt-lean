module

public import Plaquette.CutFiber
public import Plaquette.CutGrade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Two co-oriented species and their cross coefficients inside a reflected half. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]


abbrev Station (ι : Type) := Bool → (Orb ↪ ι)
def fare (ζ : ℝ) (i j : Bool) := if i = j then (1:ℝ) else 1-ζ

def bus (v w : Station ι) (ξ ζ : ℝ) := ∑ i, ∑ j, fare ζ i j • conduit (v i) (w j) ξ

theorem bus_reverse (v w : Station ι) (ξ ζ : ℝ) :
    bus w v ξ ζ = bus v w ξ ζ := by
  rw [bus,bus,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [conduit_reverse]
  cases i <;> cases j <;> rfl

theorem conduit_grade (v w : Orb ↪ ι) (ξ : ℝ) :
    Grade (Mirror.parity ι) (conduit v w ξ) 1 :=
  Grade.sum fun _ _ => (Grade.sum fun _ _ => Grade.sum fun _ _ => (corr_grade _ _).scale _).scale _

theorem bus_grade (v w : Station ι) (ξ ζ : ℝ) :
    Grade (Mirror.parity ι) (bus v w ξ ζ) 1 :=
  Grade.sum fun _ _ => Grade.sum fun _ _ => (conduit_grade _ _ _).scale _

variable (e : ι ⊕ ι ≃ κ) (r : Signs ι)

def docking (b : Bool) (v : Station ι) : Station κ := fun i => land e b (v i)

theorem conduit_left (v w : Orb ↪ ι) (ξ : ℝ) :
    Mirror.left e r (conduit v w ξ) = conduit (land e false v) (land e false w) ξ := by
  simp only [conduit,channel,map_sum,map_smul,left_corr]
  rfl

theorem bus_left (v w : Station ι) (ξ ζ : ℝ) :
    Mirror.left e r (bus v w ξ ζ) = bus (docking e false v) (docking e false w) ξ ζ := by
  simp only [bus,map_sum,map_smul,conduit_left]
  rfl

theorem conduit_right {v w : Orb ↪ ι} {x y : ℝ} (hv : ∀ a, r.val (v a) = x)
    (hw : ∀ a, r.val (w a) = y) (hn : ∀ a b, v a ≠ w b) (ξ : ℝ) :
    Mirror.right e r (conduit v w ξ) = (-(x*y)) • conduit (land e true v) (land e true w) ξ := by
  rw [conduit,conduit,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_comm _ (weight _ _)]
  congr 1
  simp only [channel,map_sum,map_smul,Finset.smul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [right_corr e r (hn _ _),hv,hw,smul_comm]
  rfl

theorem bus_right {v w : Station ι} {x y : ℝ} (hv : ∀ i a, r.val (v i a) = x)
    (hw : ∀ i a, r.val (w i a) = y) (hn : ∀ i j a b, v i a ≠ w j b) (ξ ζ : ℝ) :
    Mirror.right e r (bus v w ξ ζ) = (-(x*y)) • bus (docking e true v) (docking e true w) ξ ζ := by
  simp only [bus,map_sum,map_smul,Finset.smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [conduit_right e r (hv i) (hw j) (hn i j),smul_comm]
  rfl

end Fold


end Dimer
end Mol
end Plaquette
