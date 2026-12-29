module

public import Plaquette.BarCal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform readiness for all marked amplitudes in the physical interval. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse Coarse.Background Coarse.Choices
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}
  {p M t α b : ℝ}

theorem total_mono (ha : 0 ≤ α) (hu : α ≤ 1) (p M : ℝ) (n : ℕ) :
    total p M α n ≤ total p M 1 n := by
  have hp : 0 ≤ scalePrice p := div_nonneg (grant_pos _).le (Real.exp_pos _).le
  have hc : 0 ≤ ceiling M := (Real.exp_pos _).le
  apply Summable.tsum_le_tsum _ (toll_sum ..) (toll_sum ..)
  intro w
  rw [toll,toll]
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (shell_pos _).le
  split
  · exact le_rfl
  rw [allowance,allowance,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  gcongr

def Prepared (p M t : ℝ) (n : ℕ) (a : ℝ) :=
  ∃ ε, Tune n a ε ∧ ∀ α : ℝ, 1/144 < α → α ≤ 1/4 → Ready p M α ε t n

theorem each_depth (p M : ℝ) (d : ℕ) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ a, Stretch a (lengthR d) → Prepared p M t n a := by
  by_cases hd : 4003 ≤ lengthR d
  · obtain ⟨E,h₁,h₂,h₃⟩ := fixed_depth hd
    filter_upwards [h₃,prepare p M zero_lt_one h₁ h₂ ht,
      (total_zero p M 1).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/144/1000))]
        with n hn hh he a ha
    refine ⟨E n,hn a ha,fun α hα hu =>
      ⟨hh.nonneg,hh.free,hh.count,hh.second,hh.source,?_⟩⟩
    exact (total_mono (by linarith : 0 ≤ α) (by linarith) _ _ _).trans
      (he.trans (by linarith))
  exact Eventually.of_forall fun n a ha => (hd ha.large).elim

theorem all_widths (p M b : ℝ) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ a, Big a → a ≤ b → Prepared p M t n a := by
  obtain ⟨N,hN⟩ := exists_nat_gt (b^101)
  filter_upwards [(eventually_all_finset (range N)).mpr
    (fun d _ => each_depth p M d ht)] with n hn a ha hb
  obtain ⟨d,hd⟩ := ha.dyadic
  exact hn d (mem_range.mpr (by exact_mod_cast (depth_bound hd hb).trans hN)) a hd

end Horizon
end Plaquette
