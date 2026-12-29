module

public import Plaquette.FirthEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Use one shooting parameter for the single-pair estimates and every determinant. -/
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

def relative (s : ℝ) (Q : Contact α) (A : Finset α) (W : α → Word n)
    (c : α → ℂ) (x y : Site n) (u : Winding) (f : α → ℂ) :=
  series s (Height.field x y u) (Height.offset x y u) Q A W f / series s 0 0 Q A W c

def estimate (a t : ℝ) (k N l : ℕ) (s : ℝ) (Q : Contact α) (P : α → Label n)
    (A : Finset α) (W : α → Word n) (c : α → ℂ) (e : α → ℕ) :=
  ∀ X₀ Y₀ w U, Four a s k N l Q P A W c e X₀ Y₀ w U →
    ‖Canopy.cycle (fun i j => relative s Q A W c (X₀ i) (Y₀ j) (w i j) (U i j))‖ ≤ t

theorem ratios (g : Stretch a (lengthR d)) (h₀ : Order a d t ε N l)
    (hb : Calibrated n d m u (Choices.tiny a) (other a) E) (he : E ≤ ε)
    (v₀ : Tour a d lo hi T Q P A W c₀ e)
    (h : Works a d T (path T Q P A W c₀) lo hi m)
    (hc : chosen a d T (path T Q P A W c₀) lo hi m z₀) :
    estimate a t (levels d m) N l (T z₀) Q P A W (c₀ z₀) e := by
  intro X₀ Y₀ w U hq
  obtain ⟨δ,K,hd,hl⟩ := h₀.data
  obtain ⟨_,hb',_,hu,hv⟩ := hb
  have hs := v₀.band _ hc.mem
  have f₀ := v₀.book _ hc.mem
  have e₀ := entries g hb' hs.1 hs.2 f₀ hq
  have hp : Canopy.distant (distance N l) X₀ Y₀ := fun i j =>
    (le_max_left ..).trans_lt (hq.distant i j)
  have ht := checked hl g.big.pos hs.1 g.big.radius_pos.le hd.pos.le hd.bound hp
    hq.narrow f₀.toLayout hq.shared (fun i j => unit g h hc (e₀ i j))
  have hu' := g.big.shift_small
  have h₁ : N ≤ distance N l :=
    le_max_of_le_right (Nat.le_add_right ..)
  have h₂ := hd.apply he g.big.radius_pos.le h hc e₀ hu hv
    (by linarith) (by linarith) ht (fun i j => h₁.trans_lt (hp i j))
  have h₃ := g.big.pos.trans_le hs.1
  unfold path table Glen.source board wireData at h₂
  simp only [f₀.value h₃] at h₂
  exact h₂

end Firth
end Coarse
end Plaquette
