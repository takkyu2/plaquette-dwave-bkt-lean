module

public import Plaquette.SeedWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One and the same interpolation value compares every requested winding and every distant pair with the reference sum. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}

open Coarse.Choices Coarse.Background
variable {a : ℝ}


open Harmonic Scale
variable {T : ℝ → ℝ} {U : ℝ → α → ℂ} {l v ε : ℝ} {d₀ i₀ : ℕ}

def series (s : ℝ) (I : Flow n) (φ : Face n) (H : Contact α) (E : Finset α)
    (W : α → Word n) (c : α → ℂ) :=
  ∑ A ∈ E.powerset, term H c A * onScale s I φ (∑ i ∈ A, W i).1 0 (∑ i ∈ A, W i).2

def Tracks (a ε : ℝ) (j : ℕ) (s : ℝ) (H : Contact α) (L : α → Label n) (E : Finset α)
    (W : α → Word n) (c : α → ℂ) (e : α → ℕ) :=
  series s 0 0 H E W c ≠ 0 ∧ ∀ (x y : Site n) (w : Winding) (u : α → ℂ),
    shortBand n j w → (x=y ∨ 13440000 ≤ R (x-y)) →
    Catalogue a s H L E W u e → SameOff (wireData x y w) L E c u →
    let ratio := series s (Height.field x y w) (Height.offset x y w) H E W u / series s 0 0 H E W c
    ‖ratio-1‖ ≤ 1/10 ∧ (x=y → ‖ratio-1‖ ≤ 5*ε)

theorem Catalogue.track [DecidableEq α] (v : Catalogue a s H L E W c e)
    (ha : Big a) (hs : a ≤ s) (hu : s ≤ 2*a)
    (hc : Compared a ε s j (feed s 0 0 H L E W c)) : Tracks a ε j s H L E W c e := by
  have hp := ha.pos.trans_le hs
  have hv := v.value hp 0 0 c
  refine ⟨by rw [← show _ = series s 0 0 H E W c from hv];exact hc.1,?_⟩
  intro x y w u hw hr hcat hsame
  have hg := hcat.all ha hs hu (shortBand.field_bound hw hr) (Height.offset x y w)
    (show radius a/2 ≤ radius a by linarith [ha.radius_pos])
  have he := hc.2 x y w _ hw hg (v.matching hsame s)
  rw [hv,v.value hp] at he
  exact he

theorem Tour.compare [DecidableEq α] {w : Winding}
    (v₀ : Tour a d₀ l v T H L E W U e) (g : Stretch a (lengthR d₀))
    (hb : Calibrated n d₀ i₀ w (Choices.tiny a) (other a) ε) (he : ε ≤ 1/100) :
    ∃ t ∈ Set.Icc l v, Tracks a ε (levels d₀ i₀) (T t) H L E W (U t) e := by
  obtain ⟨hi,hf,_,hu,hv⟩ := hb
  have hz := (wide_schedule g.large hf).1
  rw [show levels d₀ 0 = d₀ by simp [levels]] at hz
  obtain ⟨t,ht,hc⟩ := (v₀.start g hz).solve g hi hf hu hv he
  exact ⟨t,ht,(v₀.book t ht).track g.big (v₀.band _ ht).1 (v₀.band _ ht).2 hc⟩

end Seed
end Plaquette
