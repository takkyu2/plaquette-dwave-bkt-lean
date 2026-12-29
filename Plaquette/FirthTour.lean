module

public import Plaquette.FirthRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Joint comparison of single ratios and determinant for the finite Poisson series. -/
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

theorem simultaneous [DecidableEq α] (v₀ : Tour a d lo hi T Q P A W c₀ e)
    (g : Stretch a (lengthR d)) (h₀ : Order a d t ε N l)
    (hb : Calibrated n d m u (Choices.tiny a) (other a) E) (he : E ≤ ε) :
    ∃ z ∈ Set.Icc lo hi, Seed.Tracks a E (levels d m) (T z) Q P A W (c₀ z) e ∧
      estimate a t (levels d m) N l (T z) Q P A W (c₀ z) e := by
  have hz := (wide_schedule g.large hb.2.1).1
  rw [show levels d 0 = d by simp [levels]] at hz
  have f₀ := v₀.start g hz
  have c := f₀.works g hb.1 hb.2.1
  unfold Works at c
  obtain ⟨z,ha⟩ := c.choose
  refine ⟨z,ha.mem,(v₀.book z ha.mem).track g.big (v₀.band _ ha.mem).1
    (v₀.band _ ha.mem).2 ?_,ratios g h₀ hb he v₀ c ha⟩
  obtain ⟨_,hf,_,hu,hv⟩ := hb
  have hl := he.trans h₀.precision.2
  refine ⟨c.nonzero ha hu hl,?_⟩
  intro x y v G hs hg hr
  have a₁ := stretch_pair g hf (f₀.root z ha.mem) hs hg hr
  refine ⟨c.ratio ha a₁ hu hv hl g.big.shift_small,?_⟩
  rintro rfl
  exact c.clean ha a₁.clean hu hv hl (by ring)

end Firth
end Coarse
end Plaquette
