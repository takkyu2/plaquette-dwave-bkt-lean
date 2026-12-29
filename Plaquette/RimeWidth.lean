module

public import Plaquette.RimeSingle
public import Plaquette.TideRescale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A single-row comparison scale when the effective duration times the aspect ratio is large. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
namespace Tide
open Crystal Crystal.Canopy
open Crystal.Flow (length length_pos)
set_option synthInstance.maxSize 4096
variable {g β u w b V : ℝ} {n d R m : ℕ}

structure Row (n d : ℕ) (t w : ℝ) : Prop where
  pos : 0 < w
  small : w^2 ≤ 23/10^17
  price : w^2 * (5*10^14*t) = length d / area n d
  exact_scale : w^2 * (5*10^14*t)*length d^(n-2) = 1

variable {t : ℝ}

theorem row (hn : 2 ≤ n) (ht : 0 < t) (he : 9 ≤ t*length d^(n-2)) :
    ∃ w, Row n d t w := by
  have hl := length_pos d
  let w := Real.sqrt (length d / area n d / (5*10^14*t))
  have hv := div_pos (div_pos hl (area_pos n d)) (by positivity : 0 < 5*10^14*t)
  have hw : 0 < w := Real.sqrt_pos.mpr hv
  have hp : w^2 * (5*10^14*t) = length d / area n d := by
    rw [show w^2 = _ from Real.sq_sqrt hv.le,div_mul_cancel₀ _ (by positivity)]
  have hx : w^2 * (5*10^14*t) * length d^(n-2) = 1 := by
    rw [hp,factor hn]
    field_simp
  exact ⟨w,hw,by linarith only [hx,mul_le_mul_of_nonneg_left he (sq_nonneg w)],hp,hx⟩

end Tide
end Surface
end Plaquette
