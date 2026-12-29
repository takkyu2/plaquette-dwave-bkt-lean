module

public import Plaquette.OneLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Point insertions of the exactly transported mode. At the first step only zero is needed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}


def mode (j : ℕ) (t : ℂ) (o : Site n) := t • marginal j o

def stripe (j : ℕ) (t : ℂ) : Batch n := singleSite (mode j t)

def modePrice (j : ℕ) (t : ℂ) := ‖t‖*(24*Real.exp 1*dial j^2)
def pointPrice (j : ℕ) (t : ℂ) := pointRate n (modePrice j t)

def multiplierCost := 9*24*Real.exp 1*512^2

theorem room_three (j : ℕ) : 3 ≤ margin j+2 := by
  have := span_pos j; unfold margin; omega

theorem mode_nonneg (j : ℕ) (t : ℂ) : 0 ≤ modePrice j t := by
  unfold modePrice; positivity

theorem mode_decr (hj : j ≤ k) (t : ℂ) : modePrice k t ≤ modePrice j t := by
  unfold modePrice dial
  gcongr
  · exact (dial_pos _).le
  · exact lengthR_pos _
  exact lengthR_le hj

theorem mode_bound (s : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1) (hr : spanR j ≤ side n)
    (hd : t = 0 ∨ dial j ≤ 1) (o : Site n) :
    Good s h j {o} (mode j t o) (modePrice j t) := by
  rcases hd with rfl | hd
  · simpa [mode,modePrice] using Good.zero s h j {o}
  exact ⟨((marginal_on _ _).mono (Subset.refl _) (room_three _)).scale _,
    (marginal_le s hh hu hr hd o).scale _⟩

theorem stripe_rates (s r : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1) (hr : spanR j ≤ side n)
    (hd : t = 0 ∨ dial j ≤ 1) :
    Rates s h j r (stripe j t : Batch n) (pointPrice j t) (multiplierCost * ‖t‖) := by
  refine ⟨fun X _ => ?_,(point_local _ j r (mode_nonneg j t)).mono ?_⟩
  · by_cases hx : ∃ o, X = {o}
    · obtain ⟨o,rfl⟩ := hx
      simpa only [stripe,pointPrice,pointRate,single_value] using mode_bound s hh hu hr hd o
    simpa [stripe,pointPrice,pointRate,single_nil _ hx] using Good.zero s h j X
  unfold modePrice multiplierCost dial
  have := lengthR_pos j
  apply le_of_eq
  field_simp

end Coarse
end Plaquette
