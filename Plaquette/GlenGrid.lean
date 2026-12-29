module

public import Plaquette.GlenFeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! All local tests follow from the original activities at the moved endpoints. -/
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

open Seed

variable {α : Type} {A : Finset α} {Q : Contact α} {P : α → Label n}
    {W : α → Word n} {c f : α → ℂ}
variable {U : Bool → Bool → α → ℂ} {X₀ Y₀ : Bool → Site n}
    {w : Bool → Bool → Winding}

open Briar

structure Consistent (X₀ Y₀ : Bool → Site n) (P : α → Label n) (A : Finset α)
    (U : Bool → Bool → α → ℂ) : Prop where
  rows : ∀ i, SameOff (apartFrom (Y₀ i) (Y₀ (!i))) P A (U i i) (U i (!i))
  cols : ∀ i, SameOff (apartFrom (X₀ i) (X₀ (!i))) P A (U i i) (U (!i) i)

def table (s : ℝ) (X₀ Y₀ : Bool → Site n) (w : Bool → Bool → Winding)
    (Q : Contact α) (P : α → Label n) (A : Finset α) (W : α → Word n)
    (U : Bool → Bool → α → ℂ) (i j : Bool) :=
  source s (board X₀ Y₀ w i j) Q P A W (U i j)

theorem checked (z : Zoomed a h ε N l)
    (ha : 0 < a) (hs : a ≤ s) (hh : 0 ≤ h) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hp : distant (distance N l) X₀ Y₀) (hw : ∀ i j, shortBand n (l+1) (w i j))
    (g : Layout Q P A W) (hf : Consistent X₀ Y₀ P A U)
    (hc : ∀ i j, unit s h (table s X₀ Y₀ w Q P A W U i j)) :
    Briar.Square s h ε X₀ Y₀ w (table s X₀ Y₀ w Q P A W U) N := by
  constructor
  · intro i
    exact share (b:=true) z ha hs hh he he' (hp i i) (hp i (!i)) (hw i i) (hw i (!i))
      g (hf.rows i) (hc i i) (hc i (!i))
  intro i
  exact share (b:=false) z ha hs hh he he' (hp.swap i i) (hp.swap i (!i)) (hw i i) (hw (!i) i)
    g (hf.cols i) (hc i i) (hc (!i) i)

end Glen
end Coarse
end Plaquette
