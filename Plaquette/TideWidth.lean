module

public import Plaquette.TideSlots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Volume and thermal scaling of the plane-difference cost. -/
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

theorem factor (hn : 2 ≤ n) (d : ℕ) :
    area n d = length d * length d ^ (n-2) := by
  rw [area,← pow_succ',show n-2+1=n-1 by omega]

theorem aspect (hn : 2 ≤ n) (d : ℕ) :
    length d / area n d ≤ 1 ∧
    length d ^ 2 * (length d / area n d) ≤ volume n d := by
  have hl : 1 ≤ length d := by unfold length;linarith only [Nat.cast_nonneg (α:=ℝ) d]
  have ha := (div_le_one (area_pos n d)).mpr
    (show length d ≤ area n d by
      rw [factor hn];exact le_mul_of_one_le_right (length_pos d).le (one_le_pow₀ hl))
  refine ⟨ha,(mul_le_of_le_one_right (sq_nonneg _) ha).trans ?_⟩
  rw [Layer.volume_count]
  exact pow_le_pow_right₀ hl hn

structure Budget (n d : ℕ) (u g β : ℝ) (R m : ℕ) (w : ℝ)
    : Prop extends Slots (volume n d) u g β R m where
  positive : 0 < w
  small : length d * w ≤ 1 ∨ Subsingleton (Fin R)
  tiny : w ≤ 6/10^21
  price : w^2 * (5*10^14 * (m*u*g^2)) = length d / area n d

theorem Slots.budget (h : Slots (volume n d) u g β R m) (hn : 2 ≤ n) :
    ∃ w, Budget n d u g β R m w := by
  let t : ℝ := 5*10^14 * (m*u*g^2)
  have ht : 3*10^40 ≤ t := by unfold t;linarith only [h.atLeast]
  have hp : 0 < t := by linarith only [ht]
  let w := Real.sqrt (length d / area n d / t)
  have hv := div_pos (div_pos (length_pos d) (area_pos n d)) hp
  have hw : 0 < w := Real.sqrt_pos.mpr hv
  have he : w^2 * t = length d / area n d := by
    rw [show w^2 = _ from Real.sq_sqrt hv.le,div_mul_cancel₀ _ hp.ne']
  refine ⟨w,h,hw,?_,?_,he⟩
  · rcases h.short with hs|hr
    · left
      apply (sq_le_sq₀ (mul_pos (length_pos d) hw).le zero_le_one).mp
      apply le_of_mul_le_mul_right _ hp
      rw [mul_pow,mul_assoc,he,one_pow,one_mul]
      exact (aspect hn d).2.trans (by unfold t;linarith only [hs,h.atLeast])
    right
    subst R
    infer_instance
  · apply (sq_le_sq₀ hw.le (by norm_num)).mp
    apply le_of_mul_le_mul_right _ hp
    rw [he]
    exact (aspect hn d).1.trans (by linarith only [ht])

end Tide
end Surface
end Plaquette
