module

public import Plaquette.GrowCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Admissibility for the entire logarithmic band. The depth has no feedback into microscopic parameters. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse Coarse.Background
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

theorem extra (m : ℕ) : rim (m+1) ≤ Real.exp (16+2*((m:ℝ)+1)) := by
  have hc : (40000:ℝ) ≤ Real.exp 16 := by
    have hh : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    convert (show (40000:ℝ) ≤ 2^16 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hh 16) using 1
    rw [← Real.exp_nat_mul];norm_num
  rw [Real.exp_add,two_mul,Real.exp_add,← sq, rim, radius]
  push_cast
  exact mul_le_mul hc (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
    (sq_nonneg _) (Real.exp_pos _).le

theorem span_le (i : ℕ) : lengthR i ≤ Real.exp i := by
  have hh : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa [lengthR,spanR,← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) hh i

theorem narrow (hm : d+20 ≤ m) : boundary d (m+1) ≤ Real.exp (radius m) := by
  refine le_trans (mul_le_mul (extra m) (span_le _) (lengthR_pos _).le (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp,radius,levels]
  push_cast
  have hn : (d:ℝ)+20 ≤ m := by exact_mod_cast hm
  nlinarith

theorem band (hd : 4003 ≤ lengthR d) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Winding, (side n:ℝ) > Real.exp (size u) →
      shortBand n (levels d (depth hd n)) u := by
  filter_upwards [reach d (d+20)] with n hn
  obtain ⟨ha,hb,hc⟩ := active hd hn
  exact fun _ hu => (hb.short (Real.exp_le_exp.mp ((hu.trans hc).le.trans (narrow ha)))).2

end Horizon
end Plaquette
