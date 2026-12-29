module

public import Plaquette.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Explicit contraction on the balanced and biased families throughout the shooting interval. -/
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

theorem test : Cap a₀ (token (radius a₀) b) (-98) := by
  rw [token,radius,div_inv_eq_mul,← mul_assoc,div_eq_mul_inv]
  exact ((g₀.big.const (by norm_num) (by norm_num)).mul g₀.big.self).mul g₀.inv

theorem test_half : Cap a₀ (token (radius a₀/2) b) (-97) := by
  rw [show token (radius a₀/2) b = 2 * token (radius a₀) b by unfold token;ring]
  exact (g₀.big.const (by norm_num) (by norm_num)).mul g₀.test

theorem weak : 36*Real.exp 1*token (radius a₀) b ^ 2 ≤ 1 :=
  (((g₀.big.const (f:=36) (by norm_num) (by norm_num)).mul g₀.big.real_exp).mul
    (g₀.test.pow 2)).le_one (by decide)

theorem biased (hs : a₀ ≤ s) : Cap a₀ (oneLoss b s (radius a₀)) (-94) :=
  (((g₀.big.const (by norm_num) (by norm_num)).mul g₀.big.real_exp).mul g₀.test_half).add
    (g₀.big.damping hs)

theorem balanced (hs : a₀ ≤ s) : lossRest b s (radius a₀) ≤ gain a₀ :=
  ((((g₀.big.const (f:=34) (by norm_num) (by norm_num)).mul g₀.big.real_exp).mul
    (g₀.test.pow 3)).add (g₀.big.damping hs)).le (by decide)

theorem setup (hs : a₀ ≤ s) (z : Wide n j k b) :
    Setup n s (radius a₀) j k b (weight a₀) (gain a₀) :=
  ⟨z,g₀.big.pos.trans_le hs,g₀.big.radius_pos,g₀.big.radius_le,g₀.big.weight_large,
    g₀.weak,g₀.balanced hs,g₀.big.inverse.bound,(g₀.big.power (-260)).le_one (by decide)⟩
end Stretch

end Choices

end Coarse
end Plaquette
