module

public import Plaquette.MovingState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Numerical scale choices that keep the shrinking interval within the domain of the estimates. -/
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

def combined (T U : ℝ) := 2*(U+multiplierCost*T)

theorem multiplierCost_pos : 0 < multiplierCost := by unfold multiplierCost; positivity

theorem axisCost_nonneg (h : ℝ) : 0 ≤ axisCost h := by unfold axisCost; positivity

structure Rule (h b r ρ T U : ℝ) : Prop where
  tpos : 0 < T
  upos : 0 ≤ U
  slim : grow b*ρ ≤ 1/4
  drift : axisCost h * U ≤ T/2
  affordable : enough b r 1 (combined T U)
  square : quadRate r b * combined T U ^ 2 ≤ U/4

variable (c : Setup n s h j k b r ρ) (a₀ : Rule h b r ρ T U)
    (ht : |v.t| ≤ width T i₀)

theorem capacity_le (ht : |v.t| ≤ width T i₀) (U : ℝ) :
    capacity (width U i₀) v.t ≤ combined T U * (1/2:ℝ)^i₀ := by
  rw [capacity,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (b:=2*(width U i₀+multiplierCost*width T i₀))
  · have := multiplierCost_pos; gcongr
  unfold width combined; exact le_of_eq (by ring)

include c a₀ ht

theorem Rule.fits : enough b r 1 (capacity (width U i₀) v.t) := by
  have hh := c.rpos
  have hg := c.wide.pos
  have he : capacity (width U i₀) v.t ≤ combined T U :=
    (capacity_le ht _).trans (mul_le_of_le_one_right
      (by have := a₀.upos; have := a₀.tpos; have := multiplierCost_pos; unfold combined; positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  have hc := (crowd_one hg.le).trans' (by norm_num : (0:ℝ) ≤ 1)
  refine le_trans ?_ a₀.affordable
  gcongr

theorem Rule.next :
    grow b*ρ*width U i₀ + quadRate r b * capacity (width U i₀) v.t ^ 2 ≤ width U (i₀+1) := by
  have hq := quadRate_pos c.one c.wide.pos
  have ht' := capacity_le ht U
  have hp : 0 ≤ capacity (width U i₀) v.t := by
    have := a₀.upos; have := multiplierCost_pos; unfold capacity width; positivity
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp ht' 2) hq.le
  rw [mul_pow,← mul_assoc] at hl
  have hs : ((1/2:ℝ)^i₀)^2 ≤ (1/2:ℝ)^i₀ :=
    sq_le (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hm := hl.trans (mul_le_mul a₀.square hs (sq_nonneg _) (by linarith [a₀.upos]))
  have ha := mul_le_mul_of_nonneg_right a₀.slim (show 0 ≤ width U i₀ by
    have := a₀.upos; unfold width; positivity)
  rw [width_succ]
  unfold width at *
  linarith

end Coarse
end Plaquette
