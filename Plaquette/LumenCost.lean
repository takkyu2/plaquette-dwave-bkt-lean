module

public import Plaquette.LumenSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Propagate the error in the marked electronic sum through a change of normalization. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

variable {u v κ Q : ℕ → ℝ} {Y : ℕ → Cell O I B} {φ : ℕ → ℕ}

variable {q s : ℕ → ℝ} {a : ℝ} {X W : (n : ℕ) → Site n}

variable {A : ArrayOf Z} {k : ℕ → Option ℕ}

theorem remote_ne (h : Remote X W) : ∀ᶠ n in atTop, X n ≠ W n := by
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn he
  simp only [he,sub_self,R_zero,lt_self_iff_false] at hn

theorem cost_raw {r s a b z e m : ℝ} (hr : 0 < r) (hs : 0 < s) (hz : r ≤ z)
    (hm : 1/2 ≤ m) (he : |a-b| ≤ e) :
    |r*a/m - r/s*(s*b/m)| ≤ 2*(z*e) := by
  have h := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hm
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hs.ne',← sub_div,← mul_sub,
    abs_div,abs_mul,abs_of_pos hr,abs_of_pos h]
  refine (div_le_div_of_nonneg_left (mul_nonneg hr.le (abs_nonneg _)) (by norm_num) hm).trans ?_
  linarith only [mul_le_mul hz he (abs_nonneg _) (hr.le.trans hz)]

theorem Slice.compare (h : Slice G k Y V β p) (hK : 134400000 < K)
    (hq : Tendsto (fun n => ratio G (k n) β n) atTop (𝓝 (bead K)))
    (hxy : Remote X W) (i j : Z) :
    Tendsto (fun n => raw G V (k n) β K (X n) (W n) i j -
      (renorm (ratio G (k n) β n) (X n) (W n) / renorm (ratio (Y n) none β n) (X n) (W n))
        * raw (Y n) V none β K (X n) (W n) i j) atTop (𝓝 0) := by
  have ht := (small_product p).const_mul 2
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [h,modest hK hq,remote_ne hxy] with n hn hh hi
  have he := (hn.2.2 _ _ hi i j).sum (charge_sum _ _ _ hn.1 _ _ _ _)
    (charge_sum _ _ _ (fun _ h => by cases h) _ _ _ _)
  exact cost_raw (Real.exp_pos _) (Real.exp_pos _) (hh _ _)
    (mass_lower (by linarith : 1344000 ≤ K) _ _) he

end Lumen
end Plaquette
