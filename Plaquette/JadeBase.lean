module

public import Plaquette.JadeScalar
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! No zero on the real circle, with enough margin to pay the inverse costs already reserved in the polymer budget. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

theorem base_pos (ha : Big a) : 0 < Theta.target a :=
  (Theta.Width.low_pos ha).trans_le (Theta.Width.start ha)

theorem base_small (ha : Big a) : Theta.target a ≤ 1 :=
  (Theta.Width.stop ha).trans (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ ha.one) |>.trans
    (by norm_num))

theorem margin (ha : Big a) :
    Real.pi^2 / Theta.target a ≤ 6*Theta.mass (Theta.low a) := by
  have hp := Theta.Width.low_pos ha
  have hs := Theta.Width.low_small ha
  have hh : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _) hp (Theta.Width.start ha)) ?_
  refine le_trans (div_le_div_of_nonneg_right hh hp.le) ?_
  rw [Theta.mass,← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=2) hp.le hs) hp.le,hp]

theorem bottom (ha : Big a) (y : ℝ) :
    let b := Theta.target a / Real.pi
    2 * (rent a)⁻¹ ≤ Jacobi.constant b *
      ∑' k : ℤ, Real.exp (-Real.pi*(((k:ℝ)-y)^2/b)) := by
  intro b
  have hp := Real.pi_pos
  have ht := base_pos ha
  have hb : 0 < b := div_pos ht hp
  have hu : b ≤ 1 := div_le_one_of_le₀ ((base_small ha).trans (by linarith [Real.two_le_pi])) hp.le
  have hc : 1 ≤ Jacobi.constant b := by
    rw [Jacobi.constant,le_div_iff₀ (by positivity),one_mul]
    exact Real.rpow_le_one hb.le hu (by norm_num)
  refine le_trans ?_ (mul_le_mul hc ((Jacobi.scalar_sum hb y).le_tsum ⌊y⌋
    (fun j _ => (Real.exp_pos _).le)) (Real.exp_pos _).le (Jacobi.normalizer hb).le)
  rw [one_mul,rent,Theta.inverseCost,mul_inv,← mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_mul,← Real.exp_neg,Real.exp_le_exp,neg_mul,neg_le_neg_iff]
  have he : ((⌊y⌋:ℝ)-y)^2 ≤ 1 := by
    nlinarith [Int.floor_le y,Int.lt_floor_add_one y]
  refine le_trans ?_ (margin ha)
  unfold b
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg Real.pi)]

end Angular
end Plaquette
