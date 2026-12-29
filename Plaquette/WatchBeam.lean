module

public import Plaquette.WatchCount
public import Plaquette.RayCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Plane probes carry exactly one pair in path space, and the other boundary carries no cut charge. -/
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

open Crystal.Layer (flatWeight)
variable (S : Solid n) (a : Fin n) (b : Cycle d)

abbrev Trail (a : Fin n) (d N m j : ℕ) := Paths (Gate a d) (subdivide j (circle N m))
def selected {a : Fin n} (c : Gate a d) := if c.1.1 then 0 else carried c

def through (a : Fin n) (d N m j : ℕ) : Trail a d N m j → ℝ :=
  Phase.count carried (subdivide j (circle N m))
def crossingMark (a : Fin n) (d N m j : ℕ) : Trail a d N m j → ℝ :=
  Phase.count selected (subdivide j (circle N m))

def base (g β δ : ℝ) (N m j : ℕ) :=
  (panel S a b g β δ N m).vacuum (circle N m) j
def vector (d : ℕ) (δ : ℝ) (N m : ℕ) (c : Bool) :=
  pencil (N:=N) (m:=m) S.l δ (seamWeight c (flatWeight a d))
def beam (d : ℕ) (g δ : ℝ) (N m j : ℕ) (c : Bool) : Sq (Trail a d N m j) :=
  takePairs (circle N m) j (feed S a g δ) (vector S a d δ N m c)

def flow (i : Label (Face a d) N m) := -electron i.2.2.1 + -electron i.2.2.1

theorem feed_support (i : Label (Face a d) N m) (c : Bool) (z : Tick N m) (e : Gate a d)
    (h : feed S a g δ i c z e ≠ 0) : e = entrance a i c := by
  by_contra hh
  simp [feed,Fold.ray,spur,hh] at h

theorem carries_all (g δ : ℝ) (j : ℕ) (i : Label (Face a d) N m) :
    Shift (through a d N m j) (pairOp (circle N m) j (feed S a g δ i)) (flow a i) := by
  apply Phase.pair_shift
  intro c z e he
  rw [feed_support S a i c z e he]
  rfl

theorem carries_cut (g δ : ℝ) (j : ℕ) (c : Bool) (i : Label (Face a d) N m)
    (hi : vector S a d δ N m c i ≠ 0) :
    Shift (crossingMark a d N m j) (pairOp (circle N m) j (feed S a g δ i))
      ((if c then 0 else 1)*flow a i) := by
  have hx : i.1.1 = c := by
    by_contra hh
    simp [vector,pencil,seamWeight,hh] at hi
  have he : ((if c then 0 else 1)*flow a i) =
      -(if c then 0 else electron i.2.2.1) + -(if c then 0 else electron i.2.2.1) := by
    cases c <;> simp [flow]
  rw [he]
  apply Phase.pair_shift
  intro k z e h
  rw [feed_support S a i k z e h]
  simp only [selected,entrance,hx,carried]

theorem charged (g β δ : ℝ) (N m j : ℕ) :
    Bridge (through a d N m j) (crossingMark a d N m j)
      (base S a b g β δ N m j) (beam S a d g δ N m j false) (beam S a d g δ N m j true) := by
  refine banks ((tracker S g a b (durationAt (N:=N) (m:=m) β δ)).balance (circle N m) j)
    (t:=flow a) ?_ (carries_all S a g δ j)
    (carries_cut S a g δ j false) (carries_cut S a g δ j true)
  intro i
  unfold flow electron
  split <;> norm_num

theorem commute_beams (d : ℕ) (g δ : ℝ) (N m j : ℕ) :
    Commute (beam S a d g δ N m j false) (beam S a d g δ N m j true) :=
  assemble_comm _ (fun _ _ => pair_comm _ _ _ _) _ _

end Fold


end Dimer
end Mol
end Plaquette
