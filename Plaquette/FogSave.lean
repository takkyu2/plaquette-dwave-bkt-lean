module

public import Plaquette.FogNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A fixed reserve pays the drift of the reference Gaussian and propagation to the complex disk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Fog
open Harmonic Beads Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K r R M : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Seed.Coat.Part n} {u v : Current n}
  {I : Type} [Fintype I] [DecidableEq I]
open Cable

theorem spare (ha : Big a) (hab : 2*a ≤ b) : 4*Seed.Coat.small b ≤ Seed.Coat.small a := by
  have hp := ha.pos
  have h : a ≤ b := by linarith
  have hh := hp.trans_le h
  have hr : rent a ≤ rent b := by
    unfold rent Theta.inverseCost Theta.mass Theta.low
    gcongr
  have h₁ : Seed.Circuit.ramp a ≤ Seed.Circuit.ramp b := by
    unfold Seed.Circuit.ramp Coarse.Choices.weight
    simp only [zpow_ofNat]
    gcongr
  have h₂ : 2*Seed.boost a ≤ Seed.boost b := by
    unfold Seed.boost
    simp only [zpow_ofNat]
    have ht : (2:ℝ) ≤ 2^(1720:ℕ) := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ 1720 by decide)
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [← mul_pow]
    gcongr
  have h₃ := ramp_large ha
  have h₄ : 0 < Seed.boost a := zpow_pos hp _
  have h₅ := rent_pos a
  have he : 10^17 * (Seed.Circuit.ramp a)^2 * (2*Seed.boost a)^2 * rent a ≤
      10^17 * (Seed.Circuit.ramp b)^2 * (Seed.boost b)^2 * rent b := by gcongr
  have hb : Big b := ha.trans h
  have hb₁ := ramp_large hb
  have hb₂ : 0 < Seed.boost b := zpow_pos hb.pos _
  have hb₃ := rent_pos b
  rw [Seed.Coat.small,Seed.Coat.small,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  convert he using 1 <;> ring

theorem reserve_le (hb : Big b) : 2*reserve b ≤ 1 := by
  have h₁ := ramp_large hb
  have h₂ : 1 ≤ Seed.boost b := one_le_zpow₀ hb.one (by decide)
  have h₃ : 1 ≤ rent b := by
    unfold rent Theta.inverseCost
    have hx : 0 < b := hb.pos
    linarith [Real.one_le_exp (by unfold Theta.mass Theta.low;positivity :
      0 ≤ 6 * Theta.mass (Theta.low b))]
  have ht : Seed.Coat.small b ≤ 1 := by
    unfold Seed.Coat.small
    exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ h₁)) (one_le_pow₀ h₂)) h₃) (by positivity)
  have he := (le_div_iff₀ (by positivity : 0 < 3*(|fee 1|+1))).mp
    (show reserve b ≤ Seed.Coat.small b / (3*(|fee 1|+1)) from min_le_right ..)
  have hp := reserve_pos hb
  nlinarith [abs_nonneg (fee 1)]

theorem fits (ha : Big a) (hab : 2*a ≤ b) : (3*(4*reserve b))*fee 1 ≤ Seed.Coat.small a := by
  have hb := ha.trans (show a ≤ b by linarith [ha.pos])
  linarith only [reserve_fit hb le_rfl,spare ha hab]

end Fog
end Plaquette
