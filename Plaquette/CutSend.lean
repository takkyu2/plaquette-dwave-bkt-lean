module

public import Plaquette.CutLight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Signs on a single odd insertion, before cancellation within each pair. -/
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
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


theorem half_add (b : Bool) (X Y : Op ι) :
    halfPush b (X+Y) = halfPush b X + halfPush b Y := by
  cases b <;> simp only [halfPush,ite_true,Bool.false_eq_true,ite_false,add_mul,
    kronecker_add,add_kronecker]

theorem half_scale (b : Bool) (t : ℝ) (X : Op ι) :
    halfPush b (t • X) = t • halfPush b X := by
  cases b <;> simp only [halfPush,ite_true,Bool.false_eq_true,ite_false,Matrix.smul_mul,
    kronecker_smul,smul_kronecker]

variable (e : ι ⊕ ι ≃ κ) (r : Signs ι)

theorem send_signal (v : Orb ↪ ι) {t : ℝ} (hr : ∀ j, r.val (v j) = t)
    (k : Port) (b q : Bool) :
    signal (land e b v) k (xor b q) =
      multiplier b q t • (Mirror.port e r).push (halfPush b (signal v k q)) := by
  have he (i : Orb) : land e b v i = e (Surface.put b (v i)) := rfl
  simp only [signal,Fintype.sum_bool,he,port_mode e r,hr,half_add,half_scale,
    map_add,map_smul,smul_add,smul_comm (multiplier b q t)]

theorem send_lamp (v : Station ι) {t : ℝ} (hr : ∀ i j, r.val (v i j) = t)
    (b q k u : Bool) :
    lamp (docking e b v) (xor b q) k u =
      multiplier b q t • (Mirror.port e r).push (halfPush b (lamp v q k u)) := by
  simp only [lamp,docking,merge,Local.polarity,Bool.false_eq_true,ite_false,one_smul,
    send_signal e r _ (hr false),send_signal e r _ (hr true),half_add,map_add,smul_add]

variable (a : Fin n) (b : Cycle d)

theorem send_ink (l : Levels) (δ : ℝ) (s : Bool) (i : Label (Half a d) N m) (u : Bool)
    (z : Tick N m) :
    ink l δ stage (twirl (cells a b) s i) u z =
      multiplier s i.2.2.1 (tint a i.1) •
        (foldMap a b).push (onSide (Mirror.parity (Strip a d)) s (ink l δ (desk a) i) u z) := by
  change _ = _ • (foldMap a b).push (halfPush s (ink l δ (desk a) i u z))
  simp only [ink,pen,tag,twirl,← docking_desk a b,foldMap,send_lamp (plan a b) (colors a d) _ (common a i.1),
    half_scale,map_smul,smul_comm (multiplier s i.2.2.1 _)]

end Fold


end Dimer
end Mol
end Plaquette
