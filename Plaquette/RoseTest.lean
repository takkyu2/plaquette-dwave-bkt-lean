module

public import Plaquette.RoseWedge
public import Plaquette.FaceRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The exact collection of moments needed on one time interval. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {d : ℕ} {S : Type} [Fintype S]
open Crystal
open Flow (length length_pos length_card)


abbrev Planes (I : Type) (d : ℕ) := Cycle d → Pair I

def grad (V : Planes I d) (i : Cycle d) := V (i+1) - V i

structure Test (φ : Form I) (V : Planes I d) (B w : ℝ) where
  weighs : Pair I → ℝ → Prop
  positive : ∀ {x p}, weighs x p → 0 ≤ p
  unit : ∀ i, weighs (V i) 1
  diff : ∀ i j, weighs (V i - V j) w
  many : ∀ s : Finset (Cycle d), weighs (∑ i ∈ s, grad V i) w
  two : ∀ {x y p q}, weighs x p → weighs y q → ∀ b e : Bool,
    |φ (act (x b) * act (y e))| ≤ B * (p*q)
  four : ∀ {x y z t p q r u}, weighs x p → weighs y q → weighs z r → weighs t u →
    |φ (wedge x y * wedge z t)| ≤ B*(p*q)*(r*u)

end Rose
end Surface
end Plaquette
