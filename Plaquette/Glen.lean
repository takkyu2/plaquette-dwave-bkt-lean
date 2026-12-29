module

public import Plaquette.BriarPlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Subtract the common source before estimating slopes, even at its site. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Glen
open Harmonic Canopy Background Loam

variable {n j k l d r L N : ℕ} {X Y : Label n} {o x y z : Site n} {F G : Batch n}
    {s h a t ε δ : ℝ} {D H : Background n} {u v : Winding} {b : Bool}


def fst (b : Bool) (x y : Site n) := if b then x else y

def line (b : Bool) (o x : Site n) (u : Winding) :=
  wireData (fst b o x) (fst b x o) u

theorem compatible_sub (hd : D.compatible) (he : H.compatible) :
    (Loam.drift D H).compatible := by
  unfold compatible
  simp only [Loam.drift,rot_sub,sub_add_sub_comm]
  exact fun i x => (hd i x).sub (he i x)

theorem compatible_line (b : Bool) (o x y : Site n) (u v : Winding) :
    (Loam.drift (line b o x u) (line b o y v)).compatible :=
  compatible_sub (wire_compatible _ _ _) (wire_compatible _ _ _)

theorem split (b : Bool) (o x y : Site n) (u v : Winding) :
    (Loam.drift (line b o x u) (line b o y v)).field =
      slope (voltage (fst b y x) (fst b x y)) +
      (constant n (Height.drift (fst b o x) (fst b x o) u) -
       constant n (Height.drift (fst b o y) (fst b y o) v)) := by
  simp only [Loam.drift,line,wireData,field_eq,add_sub_add_comm]
  congr 1
  ext i z
  cases b <;>
    simp only [fst,ite_false,ite_true,Bool.false_eq_true,Height.slope,Height.voltage,
      Height.source,mulVec_sub,Pi.neg_apply,Pi.sub_apply] <;> ring

theorem remote_pair (hx : reach0 j < R (o-x)) (hy : reach0 j < R (o-y)) (b : Bool) :
    remoteAt j (fst b y x) (fst b x y) o := by
  intro a ha
  unfold faultsOf at ha
  split at ha
  · simp at ha
  rcases mem_insert.mp ha with rfl|ha
  · cases b
    · exact hx
    exact hy
  obtain rfl := mem_singleton.mp ha
  cases b
  · exact hy
  exact hx

theorem quarter (hu : shortBand n (j+1) u) (x y : Site n) (i : Bool) (z : Site n) :
    |constant n (Height.drift x y u) i z| ≤ limit j/4 := by
  refine (background_const hu x y i z).trans_eq ?_
  have hl : lengthR (j+1) = lengthR j * 2 := by simp [lengthR,spanR,pow_succ]
  rw [limit,limit,hl,_root_.mul_inv_rev]
  ring

end Glen
end Coarse
end Plaquette
