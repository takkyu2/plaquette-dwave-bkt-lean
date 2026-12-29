module

public import Plaquette.WatchAngle
public import Plaquette.RayLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Track the signed half-electron number at every channel of the folded crystal. -/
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


open Surface.Phase Filter Topology

def carried {a : Fin n} (c : Gate a d) := electron c.2.2.2

omit [Fintype ι] [DecidableEq ι] in
theorem quiet_sub {X Y : Op ι} {r : ℝ} (h : Shift (numberHalf ι) X r)
    (k : Shift (numberHalf ι) Y r) : Shift (numberHalf ι) (X-Y) r := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ Y]; exact h.add (k.smul _)

theorem quiet_core (v : Orb ↪ ι) (l : Levels) (p : ℝ) (σ : Bool) :
    Shift (numberHalf ι) (atCore v l p σ) 0 := by
  have hb (i j) : Shift (numberHalf ι) (band v i j) 0 :=
    Shift.sum fun _ _ => (hop_quiet _ _).smul _
  have hu : Shift (numberHalf ι) (repel v) 0 :=
    Shift.sum fun _ _ => (hub_quiet _ _).smul _
  have hc (i) : Shift (numberHalf ι) (countAt v i) 0 := (number_shift _ _).add (number_shift _ _)
  rw [structure_core]
  have h₁ := ((hb 0 4).add (hb 1 4)).add ((hb 2 5).add (hb 3 5))
  have h₂ := ((hb 0 6).add (hb 1 6)).add ((hb 2 6).add (hb 3 6))
  have h₃ := (quiet_sub (hb 0 1) (hb 2 3)).smul l.d
  have h₄ := (quiet_sub ((hc 0).add (hc 1)) ((hc 2).add (hc 3))).smul l.μ
  have h₅ := (quiet_sub (hc 4) (hc 5)).smul l.α
  exact (hu.smul _).add (((h₁.add (h₂.smul _)).add (((h₃.add h₄).add h₅).smul _)).smul _)


theorem quiet_conduit (v u : Orb ↪ ι) (ξ : ℝ) :
    Shift (numberHalf ι) (conduit v u ξ) 0 :=
  Shift.sum fun _ _ => (Shift.sum fun _ _ => Shift.sum fun _ _ => (hop_quiet _ _).smul _).smul _

theorem quiet_bus (v u : Station ι) (ξ ζ : ℝ) :
    Shift (numberHalf ι) (bus v u ξ ζ) 0 :=
  Shift.sum fun _ _ => Shift.sum fun _ _ => (quiet_conduit _ _ _).smul _

theorem quiet_signal (v : Orb ↪ ι) (k : Port) (q : Bool) :
    Shift (numberHalf ι) (signal v k q) (electron q) :=
  Shift.sum fun _ _ => (mode_transfer _ _).smul _

variable (S : Solid n) (g : ℝ) (a : Fin n) (b : Cycle d)
theorem quiet_pocket (v : Station ι) (p : ℝ) :
    Shift (numberHalf ι) (pocket S g v p) 0 :=
  quiet_sub (Shift.sum fun _ _ => quiet_core _ _ _ _) ((quiet_conduit _ _ _).smul _)

theorem quiet_slab : Shift (numberHalf (Strip a d)) (slab S g a b) 0 := by
  refine (quiet_sub (Shift.add ?_ ?_) (Shift.sum fun _ _ => quiet_pocket _ _ _ _)).add
    ((shift_id _).smul _)
  · exact Shift.sum fun _ _ => Shift.sum fun _ _ => (quiet_bus _ _ _ _).smul _
  · exact Shift.sum fun _ _ => Shift.sum fun _ _ => (quiet_bus _ _ _ _).smul _

theorem tracker {α : Type} (w : α → ℝ) :
    Tracker (board S g a b w) (numberHalf (Strip a d)) carried := by
  refine ⟨fun _ => (quiet_slab _ _ _ _).smul _,?_⟩
  intro _ i
  exact ((quiet_signal _ _ _).add ((quiet_signal _ _ _).smul _)).smul _

end Fold


end Dimer
end Mol
end Plaquette
