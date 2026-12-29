module

public import Plaquette.SheetWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Conversion of the two independent spectral bounds into the physical equal-time variance. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Time
variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

open Time.Band
namespace Sheet


variable {w : Grid n d → ℝ} {t e : ℝ}

def mixedTime (g β t : ℝ) (w v : Grid n d → ℝ) :=
  Time.pair ((network hd hn).ham g) β t (packet hd hn g w) (probes hd hn g v)

def probeTime (g β t : ℝ) (w : Grid n d → ℝ) :=
  Time.pair ((network hd hn).ham g) β t (probes hd hn g w) (probes hd hn g w)

def plain (g β : ℝ) (w : Grid n d → ℝ) :=
  distribution n d 64 g β (mix w moment * mix w moment)

theorem mixed_price (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (ht : 4176 ≤ t) (hβ : t+4176 ≤ β) (hw : Time.mass w ≤ 2) :
    |mixedTime hd hn g β t w w - probeTime hd hn g β t w| ≤ 5/10^9 := by
  let A := probes hd hn g w
  let B := mix w moment
  let H := (network hd hn).ham g
  have hx : ‖A‖ ≤ 2 := (mix_cap w (test_cap hd hn hg.le hi)).trans (by linarith only [hw])
  have hy : ‖B‖ ≤ 1 := (mix_cap w moment_norm).trans (by linarith only [hw])
  have hz : ‖A-B‖ ≤ 140000*g := (mix_diff w (test_norm hd hn hg.le)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hw hg.le])
  have he := (network hd hn).drift_sum hg.le (by norm_num at hi ⊢; exact hi) ht hβ
    (w := squareWeight 64 w) (by rwa [mass_square (by norm_num : 0 < 64)]) hx
  rw [combine_moments hd hn] at he
  have hv := pair_diff ((network hd hn).ham_sym g) (by linarith only [ht] : 0 ≤ t)
    (by linarith only [hβ] : t ≤ β) hz (show ‖A-A‖ ≤ 0 by simp) hy hx
  rw [abs_sub_comm] at hv
  refine (abs_sub_le _ (Time.pair H β t B A) _).trans ((add_le_add he hv).trans ?_)
  norm_num at hi
  linarith only [hi]

theorem exact_prices (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hw : Time.mass w ≤ 2) (β : ℝ) :
    |plain g β w - probeTime hd hn g β 0 w| ≤ 1/10^10 := by
  let A := probes hd hn g w
  let B := mix w moment
  have hx : ‖A‖ ≤ 2 := (mix_cap w (test_cap hd hn hg.le hi)).trans (by linarith only [hw])
  have hy : ‖B‖ ≤ 1 := (mix_cap w moment_norm).trans (by linarith only [hw])
  have hz : ‖A-B‖ ≤ 140000*g := (mix_diff w (test_norm hd hn hg.le)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hw hg.le])
  rw [plain,← actual hd hn,probeTime,pair_zero,abs_sub_comm]
  change |(network hd hn).avg g β (A*A) - (network hd hn).avg g β (B*B)| ≤ _
  rw [← map_sub]
  change |(network hd hn).avg g β (A*A - B*B)| ≤ _
  rw [show A*A - B*B = (A-B)*A + B*(A-B) by rw [sub_mul,mul_sub]; abel]
  exact (((network hd hn).law g β).bound _).trans
    ((plus_cap (product_le hz hx) (product_le hy hz)).trans
      (by norm_num at hi; linarith only [hi]))

end Sheet

end Crystal
end Plaquette
