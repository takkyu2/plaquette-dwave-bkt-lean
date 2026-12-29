module

public import Plaquette.Feed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One reference choice for all winding sectors and insertions admitted at a given depth. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

open Scale
variable {s h b r ρ T U l₀ u₀ : ℝ} {v : State n} {a i₀ m : ℕ}
    {q : ℝ → ℝ} {S : Set ℝ}
variable {E V W C δ : ℝ} {D : Background n} {G : Batch n} {J : ℕ → ℕ}
    {p : ℝ → State n} {x₀ : ℝ}
variable {M B A C₀ : ℝ} {P₀ : ℝ → Batch n}


namespace Choices
open Harmonic Background
variable {a₀ f g : ℝ} {p₁ p₂ : ℤ}

open Filter
def Compared (a e : ℝ) (s : ℝ) (k : ℕ) (F : Batch n) :=
  read 0 F ≠ 0 ∧ ∀ (x y : Site n) (u : Winding) (G : Batch n), shortBand n k u →
    Sized s (radius a/2) 0 (weight a) G (initial a) → (wireData x y u).Matches s 0 F G →
    ‖read 0 G / read 0 F - 1‖ ≤ 1/10 ∧ (x=y → ‖read 0 G / read 0 F - 1‖ ≤ 5*e)

theorem Feed.solve (w : Feed a₀ d q P₀ l₀ u₀) (g₀ : Stretch a₀ (lengthR d))
    (hm : 0 < m) (hb : lengthR (levels d m) ≤ side n)
    (hu : ends n (levels d m) m (tiny a₀) E) (hv : ends n (levels d m) m (other a₀) E)
    (he : E ≤ 1/100) :
    ∃ x₀ ∈ Set.Icc l₀ u₀, Compared a₀ E (q x₀) (levels d m) (P₀ x₀) := by
  have c := w.works g₀ hm hb
  unfold Works at c
  obtain ⟨z,ha⟩ := c.choose
  refine ⟨z,ha.mem,c.nonzero ha hu he,?_⟩
  intro x y u G hs hg hr
  have a₁ := stretch_pair g₀ hb (w.root z ha.mem) hs hg hr
  refine ⟨c.ratio ha a₁ hu hv he g₀.big.shift_small,?_⟩
  rintro rfl
  exact c.clean ha a₁.clean hu hv he (by ring)

theorem Big.solve (ha : Big a₀) (he : 0 < E) (hc : E ≤ 1/100) :
    ∃ d : ℕ, Stretch a₀ (lengthR d) ∧ ∀ u : Winding, ∀ᶠ n : ℕ in atTop,
      ∃ k : ℕ, shortBand n k u ∧ ∀ {q : ℝ → ℝ} {P : ℝ → Batch n} {l r : ℝ},
        Feed a₀ d q P l r → ∃ t ∈ Set.Icc l r, Compared a₀ E (q t) k (P t) := by
  obtain ⟨d,hd⟩ := ha.dyadic
  refine ⟨d,hd,fun u => ?_⟩
  have ht : 0 ≤ tiny a₀ := (zpow_pos ha.pos _).le
  have hv : 0 ≤ other a₀ := (zpow_pos ha.pos _).le
  filter_upwards [calibrated hd.large u ht hv he] with n hn
  obtain ⟨m,hm,hb,hf,h₁,h₂⟩ := hn
  exact ⟨_,hf,fun {_ _ _ _} w => w.solve hd hm hb h₁ h₂ hc⟩

end Choices

end Coarse
end Plaquette
