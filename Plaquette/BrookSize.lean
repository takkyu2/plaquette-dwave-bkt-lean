module

public import Plaquette.BrookPowers
public import Plaquette.GrowLeak
public import Plaquette.SkyRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Absolute charge errors uniform in the marked pair and in the winding band. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Brook
open Filter Topology Metric MeasureTheory Cloud
open scoped Interval
variable {f g v u : ℝ → ℂ} {F G : ℂ → ℂ} {x y z c : ℂ} {k n : ℕ}
  {R M A B S T D C d a b t r h p q l : ℝ}

def scale (n : ℕ) := (side n:ℝ)^(1/100:ℝ)

theorem scale_pos (n : ℕ) : 0 < scale n := Real.rpow_pos_of_pos (Flux.side_pos _) _

theorem scale_side (n : ℕ) : scale n ^ 100 = side n := by
  rw [scale,← Real.rpow_mul_natCast (Flux.side_pos _).le]
  norm_num

theorem scale_size (n : ℕ) : scale n ^ 200 = (side n:ℝ)^2 := by
  rw [show (200:ℕ) = 100*2 by decide,pow_mul,scale_side]

theorem scale_infty : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp
    (tendsto_natCast_atTop_atTop.comp
      (show Tendsto side atTop atTop from tendsto_add_atTop_nat 4))

open Coarse.Sky

theorem radius (n : ℕ) (a R : ℝ) :
    window n a R = R*early a/scale n^10 := by
  rw [window,scale,Real.rpow_neg (Flux.side_pos _).le,div_eq_mul_inv,
    ← Real.rpow_mul_natCast (Flux.side_pos _).le]
  norm_num
  ring

def Effective (R M A B C : ℝ) (n : ℕ) : Prop :=
  ∃ r h e : ℝ, Terms R M A B (1/(side n:ℝ)^2) (C/(side n:ℝ)^2) r h e ∧
    drift B e R r ≤ 1/scale n^4

theorem effective (ha : 0 < a) (hr : 0 < R) (hA : 0 < A)
    (hb : 0 ≤ B) (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, Effective (window n a R) (M*(side n:ℝ)^2) A B C n := by
  let U := R*early a
  have hu : 0 < U := mul_pos hr (zpow_pos ha _)
  filter_upwards [scale_infty.eventually (eventually_ge_atTop 2),
    scale_infty.eventually (eventually_gt_atTop (2/U)),
    scale_infty.eventually (eventually_ge_atTop (1024*M/U^3)),
    scale_infty.eventually (eventually_ge_atTop (32*M/U^2)),
    scale_infty.eventually (eventually_ge_atTop (3*(8+2*C)/A)),
    scale_infty.eventually (eventually_ge_atTop (8*B/U+4*(1+B)))] with n h₁ h₂ h₃ h₄ h₅ h₆
  have hp := scale_pos n
  have hh : 1 ≤ scale n := by linarith
  rw [Effective,radius,← scale_size]
  exact ⟨_,_,_,⟨span h₁ hu h₂ h₃ h₄,
    div_le_self (by norm_num) (one_le_pow₀ hh),one_div_le_one_div_of_le (by norm_num)
      (h₁.trans (minor hh (by decide))),by positivity,hA,hb,by positivity,
    by positivity,pay h₁ hA h₅⟩,rate h₁ hu hb h₆⟩

end Brook
end Plaquette
