module

public import Plaquette.WallCharge
public import Plaquette.FoldWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The physical cut pairs have unit pair charge and see just their own seam. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


open Plaquette.Lattice
variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


namespace Phase


variable {N n M : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (σ : U → Fin M → Local.Orb → W)


abbrev Entry (U : Type) (M N : ℕ) := Index (Bool × U) M N
abbrev Strip (W : Type) (N n : ℕ) := Paths (Lines W) (subdivide n (reel N))

def seamWeight (b : Bool) (w : U → ℝ) (x : Bool × U) := if x.1 = b then w x.2 else 0

def coeff (w : U → ℝ) (b : Bool) (i : Entry U M N) :=
  weigh (seamWeight b w) i / gain M N

def countAll (W : Type) (N n : ℕ) : Strip W N n → ℝ :=
  count transfer (subdivide n (reel N))

def countNear (W : Type) (N n : ℕ) : Strip W N n → ℝ :=
  count seam (subdivide n (reel N))

def ray (g : ℝ) (N n : ℕ) (w : U → ℝ) (b : Bool) : Sq (Strip W N n) :=
  takePairs (reel N) n (wire σ g) (coeff w b)

omit [Fintype U] [DecidableEq U] [Fintype W] in
theorem wire_support (g : ℝ) (i : Entry U M N) (b : Bool) (u : Clock N) (c : Lines W)
    (h : wire σ g i b u c ≠ 0) : c.1 = i.1.1 ∧ c.2.2 = i.2.2.2.1 := by
  have he : c = wireAt σ i b false ∨ c = wireAt σ i b true := by
    by_contra! hh
    simp [wire,strike,ite_apply,spur,hh.1,hh.2] at h
  rcases he with rfl|rfl <;> exact ⟨rfl,rfl⟩

def flow (i : Entry U M N) := -electron i.2.2.2.1 + -electron i.2.2.2.1

omit [Fintype U] [DecidableEq U] in
theorem wire_all (g : ℝ) (i : Entry U M N) :
    Shift (countAll W N n) (pairOp (reel N) n (wire σ g i)) (flow i) := by
  apply pair_shift
  intro b u c hc
  exact congrArg electron (wire_support σ g i b u c hc).2

omit [Fintype U] [DecidableEq U] in
theorem wire_near (g : ℝ) (w : U → ℝ) (b : Bool) (i : Entry U M N)
    (hi : coeff w b i ≠ 0) :
    Shift (countNear W N n) (pairOp (reel N) n (wire σ g i)) ((if b then 0 else 1)*flow i) := by
  have hx : i.1.1 = b := by
    by_contra hh
    simp [coeff,weigh,seamWeight,hh] at hi
  have he : ((if b then 0 else 1)*flow i) =
      -(if b then 0 else electron i.2.2.2.1) + -(if b then 0 else electron i.2.2.2.1) := by
    cases b <;> simp [flow]
  rw [he]
  apply pair_shift
  intro a u c hc
  obtain ⟨h₁,h₂⟩ := wire_support σ g i a u c hc
  rw [seam,h₁,hx,transfer,h₂]

omit [DecidableEq U] in
theorem bridge (a : Layers d W P E) (s : Signs W) (g z β : ℝ) (N n : ℕ) (w : U → ℝ) :
    Bridge (countAll W N n) (countNear W N n)
      ((wall a s g z (width β)).vacuum (reel N) n) (ray σ g N n w false) (ray σ g N n w true) := by
  refine banks ((wall_tracker a s g z (width β)).balance (reel N) n)
    (t := flow) ?_ (wire_all σ g) (wire_near σ g w false) (wire_near σ g w true)
  intro i
  unfold flow electron
  split <;> norm_num

end Phase

end Surface
end Plaquette
