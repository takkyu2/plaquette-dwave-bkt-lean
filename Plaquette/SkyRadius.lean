module

public import Plaquette.SkyCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A lower bound for the allowed analytic radius independent of the number of steps. -/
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
variable {W₀ X₀ Y₀ C C₀ : ℝ} {D : Background n} {H B : Batch n}

open Harmonic Background
variable {q : ℝ → ℝ} {l₀ u₀ x₀ : ℝ} {P₁ : ℝ → Batch n} {p₁ : ℂ → Batch n}
    {w₁ w₂ : Winding}

def window (n : ℕ) (a R : ℝ) := R * early a * (side n:ℝ)^(-(1/10:ℝ))

theorem window_pos (ha : Big a) (hr : 0 < R) (n : ℕ) : 0 < window n a R := by
  have ht : 0 < early a := zpow_pos ha.pos _
  unfold window;positivity

theorem window_safe (hs : Stretch a (lengthR d)) (hl : lengthR (levels d m) ≤ side n)
    (hr : 0 < R) : window n a R ≤ safeRadius a R m := by
  have ha := hs.big
  have ht : (a^(100:ℤ))^m ≤ (side n:ℝ) := by
    refine le_trans ?_ hl
    clear hl
    induction m with
    | zero => simpa only [pow_zero] using length_one (levels d 0)
    | succ m ih =>
      rw [pow_succ',length_next]
      exact mul_le_mul hs.lower ih (pow_nonneg (zpow_pos ha.pos _).le _) hs.pos.le
  apply mul_le_mul_of_nonneg_left _ (mul_pos hr (zpow_pos ha.pos (-50:ℤ))).le
  have hh : 0 < (a^(100:ℤ))^m := pow_pos (zpow_pos ha.pos _) _
  refine (Real.rpow_le_rpow_of_nonpos hh ht (by norm_num : -(1/10:ℝ) ≤ 0)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (zpow_pos ha.pos (100:ℤ)).le,
    ← Real.rpow_intCast,← Real.rpow_mul ha.pos.le,late,← Real.rpow_intCast,
    ← Real.rpow_mul_natCast ha.pos.le]
  congr 1
  push_cast
  ring

end Coarse.Sky
end Plaquette
