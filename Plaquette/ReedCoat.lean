module

public import Plaquette.ReedStack
public import Plaquette.CoatLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Agreement away from the two shifted probes permits different internal labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
namespace Reed
open Harmonic Coarse.Background Coarse.Choices Coarse.Firth Coarse.Glen Circuit Filter Topology

variable {n j k l d r L N m : ℕ} {X Y : Label n} {o x y : Site n}
    {s h a t z ε δ E : ℝ} {D : Background n} {u v : Winding} {b : Bool}
    {α : Type} {C : Circuit n α} {f g : α → ℝ}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding} {G : Bool → Bool → α → ℝ}

open Coat
variable {F H : Errors n} {U : Bool → Bool → Errors n}


def off (x y : Site n) (F H : Errors n) :=
  ∀ A ∈ pieces n, Far reachFactor (region seats A) {x,y} →
    ∀ u, On A u → H A u = F A u

theorem off.agrees (h : off x y F H) (N M : ℕ) (G : ℤ → ℝ) :
    (kit n N M).Agrees (apartFrom x y) (Coat.store F G) (Coat.store H G) := by
  intro r hr hg
  obtain ⟨ha,hu,_⟩ := mem_tiles.mp hr
  have he : Far reachFactor (region seats r.1) {x,y} := by
    simpa only [remote,apartFrom,kit,Coat.shell,spanR,pow_zero,mul_one] using hg
  rw [Coat.store,h _ ha he _ (mem_box.mp hu).1];rfl

structure Links (a : ℝ) (k N l : ℕ) (F : Errors n)
    (X₀ Y₀ : Bool → Site n) (w : Bool → Bool → Winding)
    (U : Bool → Bool → Errors n) : Prop where
  distant : Canopy.distant (Firth.floor N l) X₀ Y₀
  short : ∀ i j, shortBand n k (w i j)
  narrow : ∀ i j, shortBand n (l+1) (w i j)
  input : ∀ i j, Inputs (U i j)
  ok : ∀ i j, Coat.budget a (U i j)
  same : ∀ i j, Common (X₀ i) (Y₀ j) F (U i j)
  rows : ∀ i, off (Y₀ i) (Y₀ (!i)) (U i i) (U i (!i))
  cols : ∀ i, off (X₀ i) (X₀ (!i)) (U i i) (U (!i) i)

def Marked (a E t : ℝ) (k N l : ℕ) (F : Errors n) (z : ℝ) (X : ModelSum n) :=
  Check a E k F z X ∧
  ∀ X₀ Y₀ w U, Links a k N l F X₀ Y₀ w U →
    det t (fun i j => (X (U i j) (X₀ i) (Y₀ j) (w i j):ℂ) /
      Circuit.pay a z (X₀ i) (Y₀ j) (w i j)) (X F 0 0 0)

end Reed
end Seed
end Plaquette
