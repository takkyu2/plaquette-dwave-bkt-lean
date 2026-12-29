module

public import Plaquette.RiverMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform finite-depth calibration throughout a bounded interval of Gaussian widths. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse Coarse.Background Coarse.Choices
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}
  {p M t α b : ℝ}

theorem less_ends (h : ends n k m 1 ε) (hu : U ≤ 1) : ends n k m U ε := by
  unfold ends at *
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (1/2:ℝ)^m))
    (sq_nonneg _)

theorem less_cal (ha : Big a) (h : Calibrated n d m w 1 1 ε) :
    Calibrated n d m w (Choices.tiny a) (other a) ε :=
  ⟨h.1,h.2.1,h.2.2.1,less_ends h.2.2.2.1 ((ha.power (-2020)).le_one (by decide)),
    less_ends h.2.2.2.2 ((ha.power (-1740)).le_one (by decide))⟩

theorem fixed_depth (hd : 4003 ≤ lengthR d) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ (∀ n, 0 ≤ E n) ∧
      ∀ᶠ n in atTop, ∀ a, Stretch a (lengthR d) → Tune n a (E n) := by
  refine ⟨_,(error_zero d 1 1).comp (deep hd),?_,?_⟩
  · intro n; simp only [Function.comp_apply,error,Scale.width]; positivity
  filter_upwards [band hd,fits hd zero_le_one zero_le_one] with n hn h a ha
  refine ⟨_,?_,fun F hf hb hs =>
    hf.compare hb hs ha (less_cal ha.big h.1) h.2⟩
  intro w hw
  refine hn w (lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hw)
  rw [size_twice]
  unfold size
  linarith [abs_nonneg (w true:ℝ),abs_nonneg (w false:ℝ)]

theorem depth_bound (hs : Stretch a (lengthR d)) (hb : a ≤ b) :
    (d:ℝ) < b^101 := by
  have hd : (d:ℝ) < lengthR d := by
    rw [lengthR,spanR]
    exact_mod_cast Nat.lt_two_pow_self
  refine hd.trans_le (hs.upper.trans ?_)
  rw [zpow_ofNat]
  exact pow_le_pow_left₀ hs.big.pos.le hb _

end Horizon
end Plaquette
