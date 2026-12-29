module

public import Plaquette.TideSkew
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Two-plane determinants transported to a shared block. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}
open Rose
variable {Z : ℝ} {G : J → Duo κ α} {e g : I ↪ J}

open Crystal
variable {S : Type} {d : ℕ} {φ : Form J} {V : S → Planes J d}
    {U : Planes I d} {E : I → I → Sq κ} {f : S → (I ↪ J)}

def Transport (V : S → Planes J d) (f : S → (I ↪ J)) (U : Planes I d) : Prop :=
  ∀ s i b, act (V s i b) = smear (f s) (U i b)

def Interval (φ : Form J) (e g : I ↪ J) (E : I → I → Sq κ) (Z : ℝ) (M N : Sq κ) : Prop :=
  ∀ i j x y, φ (mark e i j * mark g x y) =
    (E i j * (M * Mᵀ) * E x y * (N * Nᵀ)).trace / Z

omit [DecidableEq I] in
theorem Transport.two (h : Transport V f U) {s t : S} {M N : Sq κ}
    (hI : Interval φ (f s) (f t) E Z M N) (i j x y : Cycle d) :
    φ (tile V i j s * tile V x y t) =
      (Current E (U i) (U j) * (M * Mᵀ) * Current E (U x) (U y) * (N * Nᵀ)).trace / Z := by
  simp only [tile,wedge,h s,h t,Current,sub_mul,mul_sub,map_sub,four_sum hI,trace_sub,sub_div]


end Tide
end Surface
end Plaquette
