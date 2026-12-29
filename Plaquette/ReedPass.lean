module

public import Plaquette.ReedOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Remove the first frequency cutoff while retaining all simultaneous comparisons. -/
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


theorem Test.pass {Y : ℂ} {X : Amount n α} {P : ℕ → Amount n α} {Q : ℕ → ℂ}
    (h : ∀ i, Test C a E t k N l f (P i) (Q i))
    (h₁ : ∀ g x y w, Tendsto (fun i => P i g x y w) atTop (𝓝 (X g x y w)))
    (h₂ : Tendsto Q atTop (𝓝 Y)) :
    Test C a E t k N l f X Y := by
  constructor
  · intro x y v g hw hxy hg hs
    have hq (i : ℕ) := (h i).1 x y v g hw hxy hg hs
    exact ⟨Gap.pass (h₁ _ _ _ _) h₂ (fun i => (hq i).1),
      fun hy => Gap.pass (h₁ _ _ _ _) h₂ (fun i => (hq i).2 hy)⟩
  intro X₀ Y₀ w G hg
  exact det.pass (fun i => (h i).2 X₀ Y₀ w G hg) (fun _ _ => h₁ _ _ _ _) h₂

theorem first [DecidableEq α] (h : C.Localized) (ha : Stretch a (lengthR d))
    (ho : Firth.Order a d t ε N l)
    (hb : Calibrated n d m u (Choices.tiny a) (other a) E) (he : E ≤ ε)
    (hf : C.Budget a f) (hp : C.Ensemble f) (i : ℕ) :
    ∃ z ∈ Theta.interval a, Test C a E t (levels d m) N l f
      (fun g x y v => C.infinite a i g z (Height.field x y v) (offset x y v))
      (C.infinite a i f z 0 0) := by
  obtain ⟨z,v,e,hz,ht,hk⟩ := pick (start h ha ho hb he hf hp i)
  exact ⟨z,hz.target,Test.pass hk
    (fun g x y v => hz.first ha.big ht C g i (Height.field x y v) (offset x y v))
    (hz.first ha.big ht C f i 0 0)⟩

def Tied (C : Circuit n α) (a E t : ℝ) (k N l : ℕ) (f : α → ℝ) (z : ℝ) (X : Amount n α) :=
  C.Testable a E k f z X ∧
  ∀ X₀ Y₀ w G, Grid C a k N l f X₀ Y₀ w G →
    det t (fun i j => X (G i j) (X₀ i) (Y₀ j) (w i j) /
      Circuit.pay a z (X₀ i) (Y₀ j) (w i j)) (X f 0 0 0)

end Reed
end Seed
end Plaquette
