module

public import Plaquette.BarReady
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

def MolPrepared (p M t : ℝ) (n : ℕ) (a : ℝ) :=
  ∃ ε, Tune n a ε ∧ ∀ α : ℝ, 1/256 < α → α ≤ 1/4 → Ready p M α ε t n

theorem each_molecular (p M : ℝ) (d : ℕ) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ a, Stretch a (lengthR d) → MolPrepared p M t n a := by
  by_cases hd : 4003 ≤ lengthR d
  · obtain ⟨E,h₁,h₂,h₃⟩ := fixed_depth hd
    filter_upwards [h₃,prepare p M zero_lt_one h₁ h₂ ht,
      (total_zero p M 1).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/256/1000))]
        with n hn hh he a ha
    refine ⟨E n,hn a ha,fun α hα hu =>
      ⟨hh.nonneg,hh.free,hh.count,hh.second,hh.source,?_⟩⟩
    exact (total_mono (by linarith : 0 ≤ α) (by linarith) _ _ _).trans
      (he.trans (by linarith))
  exact Eventually.of_forall fun n a ha => (hd ha.large).elim

theorem all_molecular (p M b : ℝ) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ a, Big a → a ≤ b → MolPrepared p M t n a := by
  obtain ⟨N,hN⟩ := exists_nat_gt (b^101)
  filter_upwards [(eventually_all_finset (range N)).mpr
    (fun d _ => each_molecular p M d ht)] with n hn a ha hb
  obtain ⟨d,hd⟩ := ha.dyadic
  exact hn d (mem_range.mpr (by exact_mod_cast (depth_bound hd hb).trans hN)) a hd

end Horizon
end Plaquette
