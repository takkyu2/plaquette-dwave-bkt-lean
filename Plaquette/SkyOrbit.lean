module

public import Plaquette.SkyEndCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Use the real shooting interval once, and start the complex perturbation from that choice. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

variable {S W : Set ℂ} {P₀ Q₀ : ℂ → Packet n} {c : ℂ → ℂ}
    {p : ℂ → Batch n} {f₀ : ℂ → ℂ}

variable {η : ℝ} {w : ℂ → Batch n}

open Choices Scale
variable {W₀ X₀ Y₀ C C₀ : ℝ} {D : Background n} {H B : Batch n}

open Harmonic Background
variable {q : ℝ → ℝ} {l₀ u₀ x₀ : ℝ} {P₁ : ℝ → Batch n} {p₁ : ℂ → Batch n}
    {w₁ w₂ : Winding}

structure Initial (a s R : ℝ) (F : Batch n) (p : ℂ → Batch n) : Prop where
  pos : 0 < R
  center : p 0 = F
  jet : Route (disk R) 0 p
  small : ∀ z ∈ disk R, Sized s (radius a) 0 (weight a) (p z) (initial a)
  sym : ∀ z ∈ disk R, Spatial 0 (p z)

theorem Initial.cloud (g : Initial a s R F p₁) :
    Cloud s (radius a) 0 (weight a) (initial a) R (virgin F) p₁ :=
  ⟨g.pos,g.center,g.jet,fun z hz => ⟨g.small z hz,g.sym z hz,.inl rfl⟩⟩

def origin (d : ℕ) (F : Batch n) (p : ℂ → Batch n) :=
  following 0 (levels d 0) (virgin F) p

def states (d : ℕ) (P : ℝ → Batch n) (x : ℝ) (i : ℕ) :=
  run (levels d) (enter (levels d 0) P) i x

abbrev Picked (a : ℝ) (d : ℕ) (q : ℝ → ℝ) (P : ℝ → Batch n) (l u : ℝ) (m : ℕ) (x : ℝ) :=
  Selected q (radius a) (weight a) (phase a) (tiny a) (levels d) P l u m x

variable (hs : Stretch a (lengthR d)) (hw : Works a d q P₁ l₀ u₀ m)
    (hc : Picked a d q P₁ l₀ u₀ m x₀) (hi : Initial a (q x₀) R (P₁ x₀) p₁)
include hs hw hc hi

theorem launch :
    Chain a (lengthR d) (q x₀) (R*early a) (levels d) (states d P₁ x₀)
      (origin d (P₁ x₀) p₁) m := by
  refine ⟨?_,hs,hw.steps _ hc.mem,fun j hj => (hc.live j hj).1,
    fun j hj => (hc.live j hj).2,fun j _ => ?_⟩
  · exact hi.cloud.advance (hw.warm.setup x₀ hc.mem) (hw.warm.affordable _)
      (hw.warm.beginning hc.mem) (zpow_pos hs.big.pos (-50:ℤ))
      ((hs.big.power (-50)).le_one (by decide)) (start_price hs)
  rw [states,run];rfl

def endBatch (d m : ℕ) (P₁ : ℝ → Batch n) (x₀ : ℝ) (p₁ : ℂ → Batch n) (z : ℂ) :=
  total (levels d) (states d P₁ x₀) (origin d (P₁ x₀) p₁) m z

def safeRadius (a R : ℝ) (m : ℕ) := reachDisk (R*early a) a m

end Coarse.Sky
end Plaquette
