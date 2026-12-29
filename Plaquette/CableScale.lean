module

public import Plaquette.CableBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The length is fixed before the small-segment tolerance. Both choices are uniform in the entire allowed compact interval of a. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Cable
open Beads Harmonic Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Part n} {u v : Current n}

theorem small_anti (ha : Big a) (hb : a ≤ b) : small b ≤ small a := by
  have hp := ha.pos
  have hh := hp.trans_le hb
  have hr : rent a ≤ rent b := by
    unfold rent Theta.inverseCost Theta.mass Theta.low
    gcongr
  have h₁ : Seed.Circuit.ramp a ≤ Seed.Circuit.ramp b := by
    unfold Seed.Circuit.ramp Coarse.Choices.weight
    simp only [zpow_ofNat]
    gcongr
  have h₂ : Seed.boost a ≤ Seed.boost b := by
    unfold Seed.boost
    simp only [zpow_ofNat]
    gcongr
  have h₃ : 0 < Seed.Circuit.ramp a := by unfold Seed.Circuit.ramp Coarse.Choices.weight;positivity
  have h₄ : 0 < Seed.boost a := by unfold Seed.boost;positivity
  have h₅ := rent_pos a
  unfold small
  gcongr

def reserve (b : ℝ) := min 1 (small b/(3*(|fee 1|+1)))
theorem reserve_pos (hb : Big b) : 0 < reserve b := by
  have := small_pos hb
  unfold reserve
  positivity

theorem reserve_fit (ha : Big a) (hab : a ≤ b) : (3*reserve b)*fee 1 ≤ small a := by
  have hh : Big b := ha.trans hab
  have he := (le_div_iff₀ (by positivity : 0 < 3*(|fee 1|+1))).mp
    (show reserve b ≤ small b / (3*(|fee 1|+1)) from min_le_right ..)
  have hp := reserve_pos hh
  refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self (fee 1)) (by positivity : 0 ≤ 3*reserve b))
    (le_trans ?_ (small_anti ha hab))
  linarith

def ChainFits (b : ℝ) (N : ℕ) :=
  ∀ a, Big a → a ≤ b → ∀ j : ℤ,
    |Circle.segment (N*(2*a^2)) j ^ N - pairBase a j| ≤ toll (reserve b) j

theorem lengths (hb : Big b) : ∀ᶠ N : ℕ in atTop, ChainFits b N := by
  filter_upwards [Circle.even_uniform (reserve_pos hb) (2*b^2)] with N hN
  intro a ha hab
  have := ha.pos
  exact hN a ha.one (by gcongr)

def tolerance (b : ℝ) (I : Type) [Fintype I] := tax I * reserve b

theorem tolerance_pos (hb : Big b) (I : Type) [Fintype I] : 0 < tolerance b I :=
  mul_pos (positive I) (reserve_pos hb)

end Cable
end Plaquette
