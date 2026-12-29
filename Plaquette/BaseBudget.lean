module

public import Plaquette.CompactGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The unperturbed trajectory fits the shooting rule, starting from the larger microscopic budget. -/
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

namespace Stretch
variable (g₀ : Stretch a₀ b)
include g₀

theorem enough_of (hf : Cap a₀ f (-500)) : enough b (weight a₀) 1 f := by
  rw [enough_iff,mul_one]
  exact ((((g₀.big.const (f:=48) (by norm_num) (by norm_num)).mul
    (g₀.big.power 260)).mul g₀.crowded).mul hf).le_one (by decide)

theorem small_path :
    enough b (weight a₀) 1 (2*initial a₀) ∧
    grow b*gain a₀*initial a₀ + quadRate (weight a₀) b*(2*initial a₀)^2 ≤ tiny a₀ := by
  have ha := g₀.big
  have hp := (ha.const (f:=2) (by norm_num) (by norm_num)).mul (ha.power (-1980))
  exact ⟨g₀.enough_of (hp.raise (by decide)),
    (((g₀.growth.mul (ha.power (-260))).mul (ha.power (-1980))).add
      (g₀.quadratic.mul (hp.pow 2))).le (by decide)⟩

theorem rule : Rule (radius a₀) b (weight a₀) (gain a₀) (phase a₀) (tiny a₀) := by
  have ha := g₀.big
  have h₄ := ha.const (f:=4) (by norm_num) (by norm_num)
  have hp := (ha.const (f:=2) (by norm_num) (by norm_num)).mul ha.unit
  refine ⟨zpow_pos ha.pos _,(zpow_pos ha.pos _).le,?_,?_,g₀.enough_of (hp.raise (by decide)),?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    exact ((g₀.growth.mul (ha.power (-260))).mul h₄).le_one (by decide)
  · exact (ha.axis.mul (ha.power (-2020))).half (by decide)
  rw [le_div_iff₀ (by norm_num)]
  exact ((g₀.quadratic.mul (hp.pow 2)).mul h₄).le (by decide)
end Stretch

end Choices

end Coarse
end Plaquette
