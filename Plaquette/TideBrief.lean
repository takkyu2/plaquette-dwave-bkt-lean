module

public import Plaquette.TideCarry
public import Plaquette.RoseResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Using the same moment estimates on every member of a disjoint partition. -/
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


open Rose Crystal Canopy
variable {T W S X : Type} {e : T ↪ W} {U : Pair T} {a : S → (T ↪ W)} {n d : ℕ}

open Flow (length)
variable [Fintype T] [Fintype W] [DecidableEq W] [Nonempty κ]
    {a : S → (T ↪ W)} {r : T → T} {j : W → W} {H : α → Sq κ} {P L Y B O Z : ℝ}
    {G : Grid n d × W → Duo κ α} {l : List α}

structure BlockPrice (U : Pair T) (P L Y B O : ℝ) (n d : ℕ) : Prop where
  size : Size (Rose.tint U) P L n d Y O
  two : Real.exp 4 * Y^2 ≤ B
  four : 4 * Real.exp 16 * Y^4 ≤ B
  price : 0 ≤ B

def brief [Fintype S] (cuts : ∀ i k, Cut H l G j L i k) (hp : ∀ s, UniformBound H l G (Rose.tint (patch (a s) U)) P Z)
    (hj : Function.Involutive j) (hu : Flip r U) (hc : ∀ s t, j (a s t) = a s (r t))
    (hd : ∀ s t, s ≠ t → ∀ i k, a s i ≠ a t k)
    (h : BlockPrice U P L Y B O n d) (hL : length d * O ≤ B ∨ Subsingleton S)
    (hn : 2 ≤ n) (i : Fin n) :
    Brief (obs H l G Z) i (fun s => patch (a s) U) j P L Y B O where
  invol := hj
  flip s := patch_flip hj (hc s) hu
  size s := patch_size (a s) h.size
  test s := Rose.test cuts (patch_flip hj (hc s) hu) (hp s) (patch_size (a s) h.size)
    h.two h.four hn i
  small := hL
  price := h.price
  nonneg := h.size.tiny.le
  sep := patches_separate hd U

end Tide
end Surface
end Plaquette
