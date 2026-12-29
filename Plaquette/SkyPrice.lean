module

public import Plaquette.SkySwing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The first radius pays for the larger initial budget. All later radii lose ten powers per step. -/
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

def pay (h b r ρ M t η : ℝ) :=
  grow b*ρ*M + quadRate r b * capacity M t ^ 2 + multiplierCost*(2*(axisCost h*M)*η)
def early (a : ℝ) := a^(-50:ℤ)
def late (a : ℝ) := a^(-10:ℤ)

variable (hz : Stretch a b)
include hz
theorem start_price :
    pay (radius a) b (weight a) (gain a) (initial a) 0 (early a) ≤ tiny a := by
  have ha := hz.big
  have h₂ := ha.const (f:=2) (by norm_num) (by norm_num)
  have hm := ha.power (-1980)
  have hp := h₂.mul hm
  rw [pay,capacity,Complex.ofReal_zero,norm_zero,mul_zero,add_zero]
  exact ((((hz.growth.mul (ha.power (-260))).mul hm).add
    (hz.quadratic.mul (hp.pow 2))).add
    (ha.multiplier.mul ((h₂.mul (ha.axis.mul hm)).mul (ha.power (-50))))).le (by decide)

theorem next_price (d : ℕ) (ht : |v.t| ≤ width (phase a) d) :
    pay (radius a) b (weight a) (gain a) (width (tiny a) d) v.t (late a) ≤
      width (tiny a) (d+1) := by
  have ha := hz.big
  have h₂ := ha.const (f:=2) (by norm_num) (by norm_num)
  have hm := ha.power (-2020)
  have hp := h₂.mul ha.unit
  have h₀ := ((((hz.growth.mul (ha.power (-260))).mul hm).add
    (hz.quadratic.mul (hp.pow 2))).add
    (ha.multiplier.mul ((h₂.mul (ha.axis.mul hm)).mul (ha.power (-10))))).half
      (show _ ≤ (-2020:ℤ) by decide)
  have h₁ := capacity_le ht (tiny a)
  have hh : 0 ≤ capacity (width (tiny a) d) v.t := by
    have h := hz.rule.upos
    have := multiplierCost_pos
    unfold capacity width
    positivity
  have hq := hz.quadratic.pos
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh h₁ 2) hq
  rw [mul_pow,← mul_assoc] at hu
  have h₃ := hu.trans (mul_le_mul_of_nonneg_left
    (sq_le (by positivity : 0 ≤ (1/2:ℝ)^d) (pow_le_one₀ (by norm_num) (by norm_num)))
    (mul_nonneg hq (sq_nonneg _)))
  change grow b * gain a * tiny a + quadRate (weight a) b * combined (phase a) (tiny a)^2 +
    multiplierCost * (2 * (axisCost (radius a)*tiny a)*late a) ≤ tiny a/2 at h₀
  have hw := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (1/2:ℝ)^d by positivity)
  rw [width_succ,pay]
  unfold width at h₃ ⊢
  linarith only [hw,h₃]

end Coarse.Sky
end Plaquette
