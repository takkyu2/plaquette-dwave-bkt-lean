module

public import Plaquette.SkyOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! At the final scale the real marginal vanishes exactly. The remaining complex family is small. -/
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

theorem safe_sub (ha : Big a) (hr : 0 < R) (m : ℕ) : disk (safeRadius a R m) ⊆ disk R :=
  Set.Subset.trans (shrink (mul_pos hr (zpow_pos ha.pos (-50:ℤ)))
    (pow_le_one₀ (zpow_pos ha.pos (-10:ℤ)).le ((ha.power (-10)).le_one (by decide))))
    (shrink hr ((ha.power (-50)).le_one (by decide)))

include hs hw hc hi hz

theorem landing (hl : spanR (levels d m) ≤ side n) (he : ends n (levels d m) m (tiny a) E) (ht : E ≤ 1/100) :
    ‖read (levels d m) (endBatch d m P₁ x₀ p₁ z) - 1‖ ≤ 1/50 := by
  have hh := ((launch hs hw hc hi).all.atPoint z hz).good
  have hu : (states d P₁ x₀ m).t = 0 := hc.terminal
  have hf : endBatch d m P₁ x₀ p₁ z =
      evolve (levels d) (states d P₁ x₀) (origin d (P₁ x₀) p₁) m z := by
    funext X
    simp [endBatch,total,State.raw,family,hu,stripe,singleSite,mode]
  rw [hf]
  exact (hh.final hs.big.radius_pos.le (by linarith [hs.big.weight_large])
    hl he
    (by linarith)).trans (by linarith)

end Coarse.Sky
end Plaquette
