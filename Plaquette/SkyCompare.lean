module

public import Plaquette.SkyWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Control of biased finite sums simultaneous in all complex sources and all small windings. -/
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

variable (hs : Stretch a (lengthR d)) (hw : Works a d q P₁ l₀ u₀ m)
    (hc : Picked a d q P₁ l₀ u₀ m x₀) (hi : Initial a (q x₀) R (P₁ x₀) p₁)
    (hz : z ∈ disk (safeRadius a R m))

def Bounded (s a : ℝ) (j : ℕ) (F : Batch n) :=
  (Real.exp (-wall n) ≤ ‖read 0 F‖ ∧ ‖read 0 F‖ ≤ Real.exp (wall n)) ∧
    ∀ (x y : Site n) (u : Winding) (G : Batch n), shortBand n j u →
      Sized s (radius a/2) 0 (weight a) G (initial a) → (wireData x y u).Matches s 0 F G →
      ‖read 0 G / read 0 F - 1‖ ≤ 1/10

theorem solve (hs : Stretch a (lengthR d)) (ha : Feed a d q P₁ l₀ u₀)
    (hb : Calibrated n d m w₁ (tiny a) (other a) E) (he : E ≤ 1/100) :
    ∃ x₀ ∈ Set.Icc l₀ u₀, ∀ (p : ℂ → Batch n) (R : ℝ), Initial a (q x₀) R (P₁ x₀) p →
      ∀ z ∈ disk (safeRadius a R m), Bounded (q x₀) a (levels d m) (p z) := by
  obtain ⟨hm,hL,hp,hu,hv⟩ := hb
  have hw := ha.works hs hm hL
  unfold Works at hw
  obtain ⟨x₀,hc⟩ := hw.choose
  have hl := ha.root x₀ hc.mem
  have hr : spanR (levels d m) ≤ side n := by unfold lengthR at hL; exact_mod_cast hL
  refine ⟨x₀,hc.mem,fun p R hi z hz => ⟨traverse_bounded hs hw hc hi hz hl hp hr hu he,?_⟩⟩
  intro x y u G h₁ hg hd
  refine (traverse hs hw hc hi hz hl h₁ x y).compare hs.big.shift_small
    (landing hs hw hc hi hz hr hu he) ?_ hg hd
  intro H h₂
  exact (h₂.final (by linarith [hs.big.radius_pos])
    (by linarith [hs.big.weight_large]) hr hv (by linarith)).trans (by linarith)

end Coarse.Sky
end Plaquette
