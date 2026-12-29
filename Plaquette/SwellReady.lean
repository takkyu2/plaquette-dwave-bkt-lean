module

public import Plaquette.SwellBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Error targets chosen after fixing the model. They apply simultaneously to all sites and both twists. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

structure Ready (p M α ε t : ℝ) (n : ℕ) : Prop where
  nonneg : 0 ≤ ε
  free : deviation (5*ε) (leak p n) ≤ t/2
  count : total p M 1 n ≤ t/2
  second : ∀ i, fee2 p M 1 n i ≤ t/2
  source : deviation (1/10) (leak p n) ≤ 101/1000
  marked : total p M α n ≤ α/1000

theorem prepare (p M : ℝ) (ha : 0 < α) {E : ℕ → ℝ}
    (he : Tendsto E atTop (𝓝 0)) (he' : ∀ n, 0 ≤ E n) (ht : 0 < t) :
    ∀ᶠ n in atTop, Ready p M α (E n) t n := by
  have hl : Tendsto (leak p) atTop (𝓝 0) := by simpa using goes_away p 0
  have hh : Tendsto (fun n => deviation (5*E n) (leak p n)) atTop (𝓝 0) := by
    simpa [deviation] using ((he.const_mul 5).mul (hl.const_add 1)).add hl
  have hv : Tendsto (fun n => deviation (1/10) (leak p n)) atTop (𝓝 (1/10)) := by
    simpa only [deviation,add_zero,mul_one] using ((hl.const_add 1).const_mul ((1:ℝ)/10)).add hl
  have ha' : ∀ᶠ n in atTop, ∀ i, fee2 p M 1 n i ≤ t/2 :=
    eventually_all.mpr fun i => (fee2_zero p M 1 i).eventually (ge_mem_nhds (half_pos ht))
  filter_upwards [hh.eventually (ge_mem_nhds (half_pos ht)),
    (total_zero p M 1).eventually (ge_mem_nhds (half_pos ht)),ha',
    hv.eventually (ge_mem_nhds (by norm_num : (1:ℝ)/10<101/1000)),
    (total_zero p M α).eventually (ge_mem_nhds (by positivity : 0 < α/1000))]
      with n h₁ h₂ h₃ h₄ h₅
  exact ⟨he' n,h₁,h₂,h₃,h₄,h₅⟩

end Horizon
end Plaquette
