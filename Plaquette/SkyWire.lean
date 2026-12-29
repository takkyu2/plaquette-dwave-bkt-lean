module

public import Plaquette.SkyLanding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Comparison with every permitted wire on the very same chemical-potential disk. -/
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

include hs hw hc hi hz

theorem traverse (hl : a ≤ q x₀) (hp : shortBand n (levels d m) w₂) (x y : Site n) :
    Leg (wireData x y w₂) (q x₀) (radius a) (weight a) 0 (levels d m)
      (initial a) (width (other a) m) (initial a + 2*unitFee a) (shift a + 2*shift a)
      (p₁ z) (endBatch d m P₁ x₀ p₁ z) := by
  have hu := hs.big.pos.trans_le hl
  have ht := hs.big.width_low hl
  unfold Works at hw
  have hd : 1 ≤ (wireData x y w₂).radius := by change 1 ≤ reachFactor;decide
  have h₀ := hw.warm.setup x₀ hc.mem
  have h₁ := hi.cloud.leg h₀ (hw.warm.affordable _) hd
    (wire_lift x y (hp.mono (Nat.zero_le _)) hu ht)
    (hs.start_debit hl (hs.big.zone x y w₂))
    (by simp [virgin,globalFee]) (safe_sub hs.big hi.pos m hz)
  have h₂ := (launch hs hw hc hi).control hd (hs.rule_debit hl (hs.big.zone x y w₂))
    (fun i h => wire_lift x y (hp.mono (schedule_mono (hw.steps _ hc.mem) h.le)) hu ht) hz
  have he : (withBatch (virgin (P₁ x₀)) (p₁ z)).raw 0 = p₁ z := raw_virgin _
  rw [he] at h₁
  exact h₁.trans h₂

theorem traverse_bounded (hl : a ≤ q x₀) (hp : shortBand n (levels d m) w₂)
    (hL : spanR (levels d m) ≤ side n) (he : ends n (levels d m) m (tiny a) E)
    (ht : E ≤ 1/100) :
    Real.exp (-wall n) ≤ ‖read 0 (p₁ z)‖ ∧ ‖read 0 (p₁ z)‖ ≤ Real.exp (wall n) := by
  refine (traverse hs hw hc hi hz hl hp 0 0).base ?_ (landing hs hw hc hi hz hL he ht)
  have ha := hs.big
  exact ((ha.power (-1980)).add
    ((ha.const (f:=2) (by norm_num) (by norm_num)).mul ha.unit)).le_one (by decide)


end Coarse.Sky
end Plaquette
