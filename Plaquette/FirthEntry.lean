module

public import Plaquette.Firth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Put all four initial series on the selected trajectory. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Firth
open Choices Seed Glen Briar
open Harmonic Canopy Background Loam

variable {n j k l d r L N : ℕ} {X Y : Label n} {o x y z : Site n} {F G : Batch n}
    {s h a t ε δ : ℝ} {D H : Background n} {u v : Winding} {b : Bool}

variable {m K : ℕ} {E : ℝ}

open Seed

variable {α : Type} {A : Finset α} {Q : Contact α} {P : α → Label n}
    {W : α → Word n} {c f : α → ℂ}
variable {U : Bool → Bool → α → ℂ} {X₀ Y₀ : Bool → Site n}
    {w : Bool → Bool → Winding}

open Briar
variable {m₀ : ℕ} {e : α → ℕ} {T : ℝ → ℝ} {c₀ : ℝ → α → ℂ} {lo hi z₀ : ℝ}

def floor (N l : ℕ) := max (distance N l) 13440000

structure Four (a s : ℝ) (k N l : ℕ) (Q : Contact α) (P : α → Label n)
    (A : Finset α) (W : α → Word n) (c : α → ℂ) (e : α → ℕ)
    (X₀ Y₀ : Bool → Site n) (w : Bool → Bool → Winding)
    (U : Bool → Bool → α → ℂ) : Prop where
  distant : Canopy.distant (floor N l) X₀ Y₀
  short : ∀ i j, shortBand n k (w i j)
  narrow : ∀ i j, shortBand n (l+1) (w i j)
  book : ∀ i j, Catalogue a s Q P A W (U i j) e
  same : ∀ i j, SameOff (board X₀ Y₀ w i j) P A c (U i j)
  shared : Consistent X₀ Y₀ P A U

theorem entries (g : Stretch a (lengthR d)) (hb : lengthR (levels d m) ≤ side n)
    (hs : a ≤ s) (hu : s ≤ 2*a)
    (f₀ : Catalogue a s Q P A W c e)
    (h : Four a s (levels d m) N l Q P A W c e X₀ Y₀ w U) (i j : Bool) :
    ready a s d m (board X₀ Y₀ w i j) (feed s 0 0 Q P A W c)
      (table s X₀ Y₀ w Q P A W U i j) := by
  have hp : 13440000 ≤ R (X₀ i-Y₀ j) := (le_max_right ..).trans (h.distant i j).le
  have h₀ := (h.book i j).all g.big hs hu
    ((h.short i j).field_bound (Or.inr hp)) (Height.offset (X₀ i) (Y₀ j) (w i j))
    (show radius a/2 ≤ radius a by linarith [g.big.radius_pos])
  exact stretch_pair g hb hs (h.short i j) h₀ (f₀.matching (h.same i j) s)

end Firth
end Coarse
end Plaquette
