module

public import Plaquette.AuroraRates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! An electronic equal-time zero mode from the same-field midpoint bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal.Light.Aurora
open Filter Topology Real
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d N : ℕ} {b g β α : ℝ}

variable [NeZero n] {Q D : Mode n d → ℝ} {E B X Y G : Table n d}

def reserve (n : ℕ) := 0.831*0.62/8+0.001-0.85*loss n-0.000001

theorem recover (h : Admits Q E)
    (he : ∀ x y, |E x y| ≤ 0.000001) (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d)
    (hb : 100*start n d ≤ b) (hx : ∀ t : Mode n d, t.1 ≠ 0 → b*spectral X t ≤ Q t)
    (hy : ∀ x y, |Y x y - X x y| ≤ 1/10^10)
    (hw : ∀ t : Mode n d, t.1 ≠ 0 →
      (8*0.62)*energyRate t*(spectral B t - spectral Y t) ≤
        D t + (4*0.62^2)*energyRate t^2*Q t)
    (hg : ∀ x y, |G x y - B x y| ≤ 0.00001)
    (hl : (∑ t, pay t * D t)/(8*0.62) + reserve n * vol n d ≤ mass window (spectral G)) :
    0.0009 * vol n d ^ 2 ≤ ∑ x, ∑ y, G x y := by
  have hc := center_mass h he hn hu hd hb hx
  have hm := mass_le back_mask_norm (by norm_num) hy
  have hs := quantum_mix (C:=fun t => spectral B t - spectral Y t) hw
  rw [mass_sub] at hs
  have ht := quantum h he hn hu hd
  have ha := mass_le back_mask_norm (by norm_num) hg
  have hp' := available n
  simp only [div_eq_mul_inv] at hp'
  norm_num at hp'
  have hp := mul_le_mul_of_nonneg_right hp' (vol_pos n d).le
  have hv : 0.0009 * vol n d ≤ (∑ x, ∑ y, G x y)/vol n d := by
    rw [← missing_zero]
    unfold reserve at hl
    rw [div_eq_mul_inv] at hl
    norm_num only [show ((8:ℝ)*0.62)⁻¹ = 25/124 by norm_num] at hl
    linarith only [hm,hs,ht,ha,hp,hl,hc]
  rw [le_div_iff₀ (vol_pos _ _)] at hv
  rw [sq,← mul_assoc]
  exact hv

end Crystal.Light.Aurora
end Plaquette
