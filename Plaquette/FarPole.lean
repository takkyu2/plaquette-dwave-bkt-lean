module

public import Plaquette.TameLift
public import Plaquette.SmallField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single unit source, viewed from any patch farther away than a fixed multiple of its size. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

namespace Background
open Matrix

open Harmonic
variable {z : Site n} {m : Winding}

def reachFactor : ℕ := 20000000000

theorem far_pole (hx : reachFactor*spanR j < R (o-x))
    (hz : R (z-o) ≤ 300 * spanR j) : 16000000000*lengthR j ≤ 1+(R (z-x):ℝ) := by
  have he := chain_dist o z x
  rw [reverse_dist o z] at he
  unfold reachFactor at hx
  unfold lengthR
  exact_mod_cast show 16000000000*spanR j ≤ 1+R (z-x) by omega

theorem pole_one (hx : reachFactor*spanR j < R (o-x))
    (hz : R (z-o) ≤ 300 * spanR j) (i : Bool) :
    |(along n i *ᵥ pole x) z| ≤ limit j / 4 := by
  have hr := lengthR_pos j
  have he := mul_le_mul_of_nonneg_right (far_pole hx hz) (abs_nonneg ((along n i *ᵥ pole x) z))
  rw [limit,← div_eq_mul_inv]
  field_simp
  linarith [slope_far i z x]

theorem pole_two (hx : reachFactor*spanR j < R (o-x))
    (hz : R (z-o) ≤ 150 * spanR j) (i l : Bool) :
    |(along n i *ᵥ pole x) (z-step l) - (along n i *ᵥ pole x) z| ≤ limit j*(lengthR j)⁻¹/2 := by
  have hp := span_pos j
  have h₁ := (chain_dist (z-step l) z o).trans (Nat.add_le_add (back_step z l) hz)
  have hh := far_pole hx (show R (z-step l-o) ≤ 300*spanR j by omega)
  have hr := lengthR_pos j
  have hs := sharp_green (is:=[l,i]) (by simp) (by simp) (z-step l) x
  change (1+(R (z-step l-x):ℝ))^2 * |(along n l *ᵥ (along n i *ᵥ pole x)) (z-step l)| ≤
    3200*105^2 at hs
  rw [along_at,sub_add_cancel,abs_sub_comm] at hs
  have he := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2)
    (abs_nonneg _)).trans hs
  unfold limit
  field_simp
  linarith

end Background

end Coarse
end Plaquette
