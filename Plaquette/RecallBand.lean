module

public import Plaquette.BudgetBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! The accumulated endpoint error is paid once after summing spatial scales. -/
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


variable {w : Grid n d → ℝ}

theorem heat_price (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 20000 ≤ β)
    (hw : Time.mass w ≤ 2) :
    |thermal hd hn g β w - probeTime hd hn g β (β/2) w| ≤ 3/10^8 := by
  let A := probes hd hn g w
  let B := mix w moment
  let H := (network hd hn).ham g
  have hx : ‖A‖ ≤ 2 := (mix_cap w (test_cap hd hn hg.le hi)).trans (by linarith only [hw])
  have hy : ‖B‖ ≤ 1 := (mix_cap w moment_norm).trans (by linarith only [hw])
  have hz : ‖A-B‖ ≤ 140000*g := (mix_diff w (test_norm hd hn hg.le)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hw hg.le])
  have he := (network hd hn).full_move hg.le (by norm_num at hi ⊢; exact hi)
    (by linarith only [hb] : 4176 ≤ β/2) (by linarith only [hb] : β/2+4176 ≤ β)
    (squareWeight 64 w) (by rwa [mass_square (by norm_num : 0 < 64)])
  rw [combine_moments hd hn] at he
  have hv := pair_diff ((network hd hn).ham_sym g) (by linarith only [hb] : 0 ≤ β/2)
    (by linarith only [hb] : β/2 ≤ β) hz hz hy hx
  rw [abs_sub_comm] at hv
  refine (abs_sub_le _ (Time.pair H β (β/2) B B) _).trans ((add_le_add he hv).trans ?_)
  norm_num at hi
  linarith only [hi]

theorem recall_bound (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 20000 ≤ β)
    (hw : Time.mass w ≤ 2) :
    plain g β w ≤ cross hd hn g β w w + thermal hd hn g β w + 1/10^7 +
      2088*cost hd hn g β w := by
  have he := loss ((network hd hn).ham_sym g) (probes_tr hd hn g w) β 4176
  rw [← pair_zero,cost_network] at he
  change probeTime hd hn g β 0 w - probeTime hd hn g β 4176 w ≤ _ at he
  have ha := (abs_le.mp (mixed_price hd hn hg hi le_rfl (by linarith only [hb] : 4176+4176 ≤ β) hw)).1
  have hdif := (abs_le.mp (mixed_price hd hn hg hi (by linarith only [hb] : 4176 ≤ β/2)
    (by linarith only [hb] : β/2+4176 ≤ β) hw)).2
  change plain g β w ≤ mixedTime hd hn g β 4176 w w - mixedTime hd hn g β (β/2) w w +
    thermal hd hn g β w + 1/10^7 + 2088*cost hd hn g β w
  linarith only [he,ha,hdif,(abs_le.mp (exact_prices hd hn hg hi hw β)).2,
    (abs_le.mp (heat_price hd hn hg hi hb hw)).1]

end Sheet

end Crystal
end Plaquette
